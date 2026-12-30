module

public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Presentations.CanonicalIdentityLinear

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open MvPolynomial

variable {g M : ℕ}

section Descent

variable {σ : Type} (K : Subfield ℂ)

private theorem linearForm_mem {f : MvPolynomial σ ℂ →ₗ[ℂ] ℂ} (hf : ∀ m, f (monomial m 1) ∈ K)
    {P : MvPolynomial σ ℂ} (hP : ∀ m, P.coeff m ∈ K) : f P ∈ K := by
  rw [P.as_sum, map_sum]
  refine K.sum_mem fun m _ => ?_
  have : monomial m (P.coeff m) = P.coeff m • monomial m (1 : ℂ) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [this, map_smul, smul_eq_mul]
  exact K.mul_mem (hP m) (hf m)

open Classical in
private def basisCoord {W : Submodule K ℂ} {n : ℕ} (w : Module.Basis (Fin n) K W) (x : ℂ) (β : Fin n) :
    K :=
  if hx : x ∈ W then w.repr ⟨x, hx⟩ β else 0

private theorem basisCoord_zero {W : Submodule K ℂ} {n : ℕ} (w : Module.Basis (Fin n) K W)
    (β : Fin n) : basisCoord K w 0 β = 0 := by
  simp only [basisCoord, W.zero_mem, dite_true]
  have : (⟨0, W.zero_mem⟩ : W) = 0 := rfl
  rw [this, map_zero, Finsupp.zero_apply]

private theorem sum_basisCoord {W : Submodule K ℂ} {n : ℕ} (w : Module.Basis (Fin n) K W) {x : ℂ}
    (hx : x ∈ W) : ∑ β, (w β : ℂ) * (basisCoord K w x β : ℂ) = x := by
  have h := congrArg (fun y : W => (y : ℂ)) (w.sum_repr ⟨x, hx⟩)
  simp only [Submodule.coe_sum, Submodule.coe_smul] at h
  conv_rhs => rw [← h]
  refine Finset.sum_congr rfl fun β _ => ?_
  simp only [basisCoord, hx, dite_true]
  rw [mul_comm]
  rfl

private def basisComponent {W : Submodule K ℂ} {n : ℕ} (w : Module.Basis (Fin n) K W)
    (P : MvPolynomial σ ℂ) (β : Fin n) : MvPolynomial σ ℂ :=
  ∑ m ∈ P.support, monomial m (basisCoord K w (P.coeff m) β : ℂ)

private theorem coeff_basisComponent {W : Submodule K ℂ} {n : ℕ} (w : Module.Basis (Fin n) K W)
    (P : MvPolynomial σ ℂ) (β : Fin n) (m : σ →₀ ℕ) :
    (basisComponent K w P β).coeff m = basisCoord K w (P.coeff m) β := by
  classical
  rw [basisComponent, coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, basisCoord_zero]; rfl

private theorem sum_basisComponent {W : Submodule K ℂ} {n : ℕ} (w : Module.Basis (Fin n) K W)
    {P : MvPolynomial σ ℂ} (hP : ∀ m, P.coeff m ∈ W) :
    ∑ β, (w β : ℂ) • basisComponent K w P β = P := by
  refine MvPolynomial.ext _ _ fun m => ?_
  rw [coeff_sum]
  simp only [coeff_smul, smul_eq_mul, coeff_basisComponent]
  exact sum_basisCoord K w (hP m)

private theorem exists_solution_subfield {ι : Type}
    (ℓ : ι → (MvPolynomial σ ℂ × MvPolynomial σ ℂ) →ₗ[ℂ] ℂ)
    (hℓ : ∀ i m, ℓ i (monomial m 1, 0) ∈ K ∧ ℓ i (0, monomial m 1) ∈ K)
    (lam : (MvPolynomial σ ℂ × MvPolynomial σ ℂ) →ₗ[ℂ] ℂ) {A B : MvPolynomial σ ℂ}
    (hAB : ∀ i, ℓ i (A, B) = 0) (hlam : lam (A, B) ≠ 0) :
    ∃ A' B' : MvPolynomial σ ℂ, (∀ m, A'.coeff m ∈ K) ∧ (∀ m, B'.coeff m ∈ K) ∧
      (∀ m, A'.coeff m ≠ 0 → A.coeff m ≠ 0) ∧ (∀ m, B'.coeff m ≠ 0 → B.coeff m ≠ 0) ∧
      (∀ i, ℓ i (A', B') = 0) ∧ lam (A', B') ≠ 0 := by
  classical
  let S : Finset ℂ := A.support.image A.coeff ∪ B.support.image B.coeff
  let W : Submodule K ℂ := Submodule.span K (S : Set ℂ)
  have hW : ∀ (P : MvPolynomial σ ℂ), (P = A ∨ P = B) → ∀ m, P.coeff m ∈ W := by
    intro P hP m
    by_cases hm : m ∈ P.support
    · refine Submodule.subset_span ?_
      rcases hP with rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hm)
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hm)
    · rw [notMem_support_iff.mp hm]; exact W.zero_mem
  let w := Module.finBasis K W
  have hind : LinearIndependent K (fun β => (w β : ℂ)) :=
    w.linearIndependent.map' W.subtype W.ker_subtype
  have hsum : ∀ f : (MvPolynomial σ ℂ × MvPolynomial σ ℂ) →ₗ[ℂ] ℂ,
      f (A, B) = ∑ β, (w β : ℂ) * f (basisComponent K w A β, basisComponent K w B β) := by
    intro f
    have hA := sum_basisComponent K w (hW A (Or.inl rfl))
    have hB := sum_basisComponent K w (hW B (Or.inr rfl))
    have : (A, B) = ∑ β, (w β : ℂ) • (basisComponent K w A β, basisComponent K w B β) := by
      ext1
      · rw [Prod.fst_sum]; simp only [Prod.smul_fst]; exact hA.symm
      · rw [Prod.snd_sum]; simp only [Prod.smul_snd]; exact hB.symm
    conv_lhs => rw [this]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul]
  have hcoeffK : ∀ (P : MvPolynomial σ ℂ) β m, (basisComponent K w P β).coeff m ∈ K := by
    intro P β m
    rw [coeff_basisComponent]
    exact (basisCoord K w (P.coeff m) β).2
  have hval : ∀ i β, ℓ i (basisComponent K w A β, basisComponent K w B β) ∈ K := by
    intro i β
    have hsplit : ℓ i (basisComponent K w A β, basisComponent K w B β) =
        (ℓ i ∘ₗ LinearMap.inl ℂ _ _) (basisComponent K w A β) +
          (ℓ i ∘ₗ LinearMap.inr ℂ _ _) (basisComponent K w B β) := by
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.inl_apply,
        LinearMap.inr_apply, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
    rw [hsplit]
    exact K.add_mem (linearForm_mem K (fun m => (hℓ i m).1) (hcoeffK A β))
      (linearForm_mem K (fun m => (hℓ i m).2) (hcoeffK B β))
  have hsol : ∀ i β, ℓ i (basisComponent K w A β, basisComponent K w B β) = 0 := by
    intro i
    have hz : ∑ β, (⟨ℓ i (basisComponent K w A β, basisComponent K w B β), hval i β⟩ : K) •
        (w β : ℂ) = 0 := by
      rw [← hAB i, hsum (ℓ i)]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [Subfield.smul_def, smul_eq_mul, mul_comm]
    have h0 := Fintype.linearIndependent_iff.mp hind _ hz
    intro β
    exact congrArg Subtype.val (h0 β)
  obtain ⟨β, -, hβ⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsum lam ▸ hlam)
  refine ⟨basisComponent K w A β, basisComponent K w B β, hcoeffK A β, hcoeffK B β, ?_, ?_,
    fun i => hsol i β, right_ne_zero_of_mul hβ⟩
  · intro m hm h
    rw [coeff_basisComponent, h, basisCoord_zero] at hm
    exact hm rfl
  · intro m hm h
    rw [coeff_basisComponent, h, basisCoord_zero] at hm
    exact hm rfl

end Descent

theorem canonicalIdentityDescent_of_linear (h : CanonicalIdentityLinear g M) :
    CanonicalIdentityDescent g M := by
  intro hM τ _ I b A B d e hA hB hid z hz _
  obtain ⟨ι, ℓ, hℓ, hiff⟩ := h hM I b
  let lam : (MvPolynomial (Characteristic g M ⊕ Characteristic g M) ℂ ×
      MvPolynomial (Characteristic g M ⊕ Characteristic g M) ℂ) →ₗ[ℂ] ℂ :=
    (MvPolynomial.aeval (biconeValue M τ z)).toLinearMap ∘ₗ LinearMap.snd ℂ _ _
  have hlam : ∀ P Q, lam (P, Q) = eval (biconeValue M τ z) Q := by
    intro P Q
    simp [lam]
  obtain ⟨A', B', hA'K, hB'K, hA'c, hB'c, hsol, hne⟩ :=
    exists_solution_subfield (levelCyclotomicField M) ℓ hℓ lam ((hiff A B).mp hid)
      (by rw [hlam]; exact hz)
  refine ⟨A', B', hA'K, hB'K, ⟨fun m hm => hA.1 (hA'c m hm), fun m hm => hA.2 (hA'c m hm)⟩,
    ⟨fun m hm => hB.1 (hB'c m hm), fun m hm => hB.2 (hB'c m hm)⟩, (hiff A' B').mpr hsol, ?_⟩
  rwa [hlam] at hne


section Linear

variable {σ : Type}

private theorem supportSum_eq (f : (σ →₀ ℕ) → ℂ) (P : MvPolynomial σ ℂ) {s : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ s) : ∑ m ∈ P.support, P.coeff m * f m = ∑ m ∈ s, P.coeff m * f m :=
  Finset.sum_subset h fun m _ hm => by rw [notMem_support_iff.mp hm, zero_mul]

private def supportSumMap (f : (σ →₀ ℕ) → ℂ) : MvPolynomial σ ℂ →ₗ[ℂ] ℂ where
  toFun P := ∑ m ∈ P.support, P.coeff m * f m
  map_add' P Q := by
    classical
    rw [supportSum_eq f (P + Q) (support_add (p := P) (q := Q)),
      supportSum_eq f P Finset.subset_union_left, supportSum_eq f Q Finset.subset_union_right,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [show (P + Q).coeff m = P.coeff m + Q.coeff m from by simp, add_mul]
  map_smul' r P := by
    rw [supportSum_eq f (r • P) (support_smul (a := r) (f := P)), RingHom.id_apply, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [coeff_smul, smul_eq_mul, mul_assoc]

private theorem supportSumMap_apply (f : (σ →₀ ℕ) → ℂ) (P : MvPolynomial σ ℂ) :
    supportSumMap f P = ∑ m ∈ P.support, P.coeff m * f m := rfl

private theorem supportSumMap_monomial (f : (σ →₀ ℕ) → ℂ) (m : σ →₀ ℕ) :
    supportSumMap f (monomial m 1) = f m := by
  classical
  rw [supportSumMap_apply, supportSum_eq f _ (support_monomial_subset (s := m) (a := (1 : ℂ))),
    Finset.sum_singleton]
  simp

private theorem exists_of_supportSumMap_ne {f : (σ →₀ ℕ) → ℂ} {P : MvPolynomial σ ℂ}
    (h : supportSumMap f P ≠ 0) : ∃ m, f m ≠ 0 := by
  obtain ⟨m, -, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨m, right_ne_zero_of_mul hm⟩

private theorem eval_eq_supportSum (x : σ → ℂ) (P : MvPolynomial σ ℂ) :
    eval x P = ∑ m ∈ P.support, P.coeff m * eval x (monomial m 1) := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← smul_eval, smul_monomial, smul_eq_mul, mul_one]

end Linear


section Jets

private def jetFrameMatrix {R : Type} [CommRing R] (I : Option (Fin g) → Characteristic g M) :
    Matrix (Option (Fin g)) (Option (Fin g)) (MvPolynomial (ThetaJetVariable g M) R) :=
  Matrix.of fun s t => t.elim (X (Sum.inl (Sum.inr (I s)))) fun j => X (Sum.inr (I s, j))

private def jetFactor {R : Type} [CommRing R] (I : Option (Fin g) → Characteristic g M)
    (b : Characteristic g M) : MvPolynomial (ThetaJetVariable g M) R :=
  X (Sum.inl (Sum.inl b)) ^ 2 * X (Sum.inl (Sum.inr (I none))) ^ (g + 1)

private theorem coeff_map_subtype_mem {τ : Type} (K : Subfield ℂ) (P : MvPolynomial τ K)
    (m : τ →₀ ℕ) : (MvPolynomial.map K.subtype P).coeff m ∈ K := by
  rw [coeff_map]
  exact (P.coeff m).2

private theorem map_jetFrameMatrix_det (K : Subfield ℂ) (I : Option (Fin g) → Characteristic g M) :
    MvPolynomial.map K.subtype (jetFrameMatrix (R := K) I).det = (jetFrameMatrix (R := ℂ) I).det := by
  rw [RingHom.map_det]
  congr 1
  ext s t
  cases t <;> simp [jetFrameMatrix]

private theorem map_jetFactor (K : Subfield ℂ) (I : Option (Fin g) → Characteristic g M)
    (b : Characteristic g M) :
    MvPolynomial.map K.subtype (jetFactor (R := K) I b) = jetFactor (R := ℂ) I b := by
  simp [jetFactor]

private theorem eval_jetFrameMatrix_det (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (I : Option (Fin g) → Characteristic g M) :
    eval (thetaJetValue M τ z) (jetFrameMatrix (R := ℂ) I).det * (2 * Real.pi * Complex.I) ^ g =
      zJacobian M τ z I := by
  have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  let v : Option (Fin g) → ℂ := fun t => t.elim 1 fun _ => 2 * Real.pi * Complex.I
  have hv : ∏ t, v t = (2 * Real.pi * Complex.I) ^ g := by
    rw [Fintype.prod_option]
    simp [v]
  rw [RingHom.map_det, ← hv, mul_comm, ← Matrix.det_mul_row]
  unfold zJacobian
  congr 1
  ext s t
  cases t with
  | none => simp [v, jetFrameMatrix, thetaJetValue, biconeValue]
  | some j =>
    simp only [v, jetFrameMatrix, thetaJetValue, RingHom.mapMatrix_apply, Matrix.map_apply,
      Matrix.of_apply, Option.elim, eval_X, Sum.elim_inr, thetaFunctionDeriv]
    rw [mul_div_cancel₀ _ h2pi]

end Jets

theorem canonicalIdentityLinearOf_holds : CanonicalIdentityLinearOf := by
  intro g M hexp hlat huniq hM I b
  let K := levelCyclotomicField M
  let D : MvPolynomial (ThetaJetVariable g M) ℂ := (jetFrameMatrix (R := ℂ) I).det
  let Y : MvPolynomial (ThetaJetVariable g M) ℂ := jetFactor (R := ℂ) I b
  let ren : MvPolynomial (Characteristic g M ⊕ Characteristic g M) ℂ →ₗ[ℂ]
      MvPolynomial (ThetaJetVariable g M) ℂ := (rename Sum.inl).toLinearMap
  let Qmap : (MvPolynomial (Characteristic g M ⊕ Characteristic g M) ℂ ×
      MvPolynomial (Characteristic g M ⊕ Characteristic g M) ℂ) →ₗ[ℂ]
        MvPolynomial (ThetaJetVariable g M) ℂ :=
    LinearMap.mulRight ℂ D ∘ₗ ren ∘ₗ LinearMap.snd ℂ _ _ -
      LinearMap.mulRight ℂ Y ∘ₗ ren ∘ₗ LinearMap.fst ℂ _ _
  have hQ : ∀ A B, Qmap (A, B) = rename Sum.inl B * D - rename Sum.inl A * Y := fun _ _ => rfl
  let ℓ : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ) →
      (MvPolynomial (Characteristic g M ⊕ Characteristic g M) ℂ ×
        MvPolynomial (Characteristic g M ⊕ Characteristic g M) ℂ) →ₗ[ℂ] ℂ := fun Av =>
    supportSumMap (fun m => jetMonomialFourierCoeff m Av.1 Av.2) ∘ₗ Qmap
  have hℓ : ∀ Av A B, ℓ Av (A, B) = jetFourierCoeff (Qmap (A, B)) Av.1 Av.2 := fun _ _ _ => rfl
  have hmon : ∀ (Av : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ)) m, supportSumMap (fun m => jetMonomialFourierCoeff m Av.1 Av.2)
      (monomial m 1) ∈ K := fun Av m => by
    rw [supportSumMap_monomial]; exact (hlat hM m Av.1 Av.2).1
  refine ⟨_, ℓ, fun Av m => ⟨?_, ?_⟩, fun A B => ?_⟩
  · show supportSumMap _ (Qmap (monomial m 1, 0)) ∈ K
    have : Qmap (monomial m 1, 0) = MvPolynomial.map K.subtype
        (-(rename Sum.inl (monomial m 1) * jetFactor (R := K) I b)) := by
      simp [hQ, Y, map_rename, map_jetFactor]
    rw [this]
    exact linearForm_mem K (hmon Av) (coeff_map_subtype_mem K _)
  · show supportSumMap _ (Qmap (0, monomial m 1)) ∈ K
    have : Qmap (0, monomial m 1) = MvPolynomial.map K.subtype
        (rename Sum.inl (monomial m 1) * (jetFrameMatrix (R := K) I).det) := by
      simp [hQ, D, map_rename, map_jetFrameMatrix_det]
    rw [this]
    exact linearForm_mem K (hmon Av) (coeff_map_subtype_mem K _)
  have h2pi : (2 * Real.pi * Complex.I) ^ g ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero))
      Complex.I_ne_zero)
  have heval : ∀ τ z, eval (thetaJetValue M τ z) (Qmap (A, B)) * (2 * Real.pi * Complex.I) ^ g =
      eval (biconeValue M τ z) B * zJacobian M τ z I -
        (2 * Real.pi * Complex.I) ^ g * eval (biconeValue M τ z) A * thetaConstant M τ b ^ 2 *
          thetaFunction M τ z (I none) ^ (g + 1) := by
    intro τ z
    rw [← eval_jetFrameMatrix_det τ z I, hQ]
    have hren : ∀ P : MvPolynomial (Characteristic g M ⊕ Characteristic g M) ℂ,
        eval (thetaJetValue M τ z) (rename Sum.inl P) = eval (biconeValue M τ z) P := by
      intro P
      rw [eval_rename]
      rfl
    rw [map_sub, map_mul, map_mul, hren, hren]
    simp only [D, Y, jetFactor, map_mul, map_pow, eval_X, thetaJetValue, Sum.elim_inl, biconeValue,
      Sum.elim_inr]
    ring
  have hiffz : IsCanonicalIdentity M I b A B ↔ ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
      ∀ z : Fin g → ℂ, eval (thetaJetValue M τ z) (Qmap (A, B)) = 0 := by
    refine forall_congr' fun τ => forall_congr' fun _ => forall_congr' fun z => ?_
    have hz := heval τ z
    constructor
    · intro h
      rw [h, sub_self] at hz
      exact (mul_eq_zero.mp hz).resolve_right h2pi
    · intro h
      rw [h, zero_mul] at hz
      exact (sub_eq_zero.mp hz.symm)
  rw [hiffz]
  constructor
  · intro hid
    have h0 := huniq (M ^ 2) (fun Av => ℓ Av (A, B)) (pow_pos hM 2) (fun Av hAv => ?_)
      (fun τ z hτ => by
        have := hexp hM (Qmap (A, B)) τ z hτ
        rw [hid τ hτ z] at this
        exact this)
    · exact fun Av => congrFun h0 Av
    · obtain ⟨m, hm⟩ := exists_of_supportSumMap_ne hAv
      exact (hlat hM m Av.1 Av.2).2 hm
  · intro h0 τ hτ z
    have h := (hexp hM (Qmap (A, B)) τ z hτ).2
    have hz : ∀ Av : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ),
        jetFourierCoeff (Qmap (A, B)) Av.1 Av.2 * biconeExponential Av.1 Av.2 τ z = 0 := by
      intro Av
      rw [← hℓ, h0 Av, zero_mul]
    simp only [hz] at h
    exact h.unique hasSum_zero

theorem canonicalIdentityDescent_of_jets (hexp : JetFourierExpansion g M)
    (hlat : JetFourierLattice g M) (huniq : FourierUniquenessSiegel g) :
    CanonicalIdentityDescent g M :=
  canonicalIdentityDescent_of_linear (canonicalIdentityLinearOf_holds g M hexp hlat huniq)

end AbcNumberFields.ThetaHeights
