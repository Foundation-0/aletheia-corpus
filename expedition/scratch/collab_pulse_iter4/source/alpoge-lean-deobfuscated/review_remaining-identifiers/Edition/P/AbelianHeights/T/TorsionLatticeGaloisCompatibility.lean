/- Reading edition
Use addition, divisibility and scaling of periods to compare the Galois actions
on balanced torsion parametrizations. Embed the abelian variety’s function
field into the fixed field so that its image generates that field over ℚ̄.
-/

module
public import P.AbelianHeights.M.ModularHypothesisChainStatements
public import P.AbelianHeights.I.IntegralFunctionsAreConstants

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Dual
open Filter AlgebraicGeometry

namespace AbelianFunctionFieldInFixedField

variable {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}

theorem smul_periodPoint (c : ℚ) (q : Fin g ⊕ Fin g → ℚ) : (c : ℂ) • remaining_condition τ q = remaining_condition τ fun j => c * q j := by
  simp only [remaining_condition, ← Matrix.mulVec_smul]
  congr 1
  funext j
  simp

theorem period_map_add3 (q q' : Fin g ⊕ Fin g → ℚ) : remaining_condition τ (fun j => q j + q' j) = remaining_condition τ q + remaining_condition τ q' := by
  simp only [remaining_condition, ← Matrix.mulVec_add]
  congr 1
  funext j
  simp

theorem lattice_add {M : ℕ} {p p' : Fin g → ℂ} (h : IsComplexStructure τ M p) (h' : IsComplexStructure τ M p') :
    IsComplexStructure τ M (p + p') := by
  obtain ⟨n, rfl⟩ := h
  obtain ⟨n', rfl⟩ := h'
  refine ⟨n + n', ?_⟩
  rw [← period_map_add3]
  congr 1
  funext j
  simp only [Pi.add_apply]
  push_cast
  ring

theorem lattice_of_dvd {m M : ℕ} (hmM : m ∣ M) {p : Fin g → ℂ} (h : IsComplexStructure τ M p) : IsComplexStructure τ m p := by
  obtain ⟨k, rfl⟩ := hmM
  obtain ⟨n, rfl⟩ := h
  refine ⟨fun j => k * n j, ?_⟩
  congr 1
  funext j
  push_cast
  ring

theorem lattice_four_smul {M : ℕ} {p : Fin g → ℂ} (h : IsComplexStructure τ M p) : IsComplexStructure τ 4 ((4 : ℂ) • p) := by
  obtain ⟨n, rfl⟩ := h
  refine ⟨fun j => M * n j, ?_⟩
  have := smul_periodPoint (τ := τ) 4 fun j => (M : ℚ) * n j
  push_cast at this ⊢
  rw [this]

theorem lattice_nat_smul (m : ℕ) {p : Fin g → ℂ} (h : IsComplexStructure τ 1 p) : IsComplexStructure τ m (m • p) := by
  obtain ⟨n, rfl⟩ := h
  refine ⟨n, ?_⟩
  have := smul_periodPoint (τ := τ) (m : ℚ) fun j => ((1 : ℕ) : ℚ) * n j
  rw [← Nat.cast_smul_eq_nsmul ℂ]
  push_cast at this ⊢
  rw [this]
  congr 1
  funext j
  ring

theorem lattice_one_of_four_smul_sub {w w' : Fin g → ℂ} (h : IsComplexStructure τ 4 ((4 : ℂ) • w - (4 : ℂ) • w')) :
    IsComplexStructure τ 1 (w - w') := by
  obtain ⟨n, hn⟩ := h
  refine ⟨n, smul_right_injective (Fin g → ℂ) (by norm_num : (4 : ℂ) ≠ 0) ?_⟩
  have := smul_periodPoint (τ := τ) 4 fun j => ((1 : ℕ) : ℚ) * n j
  simp only
  rw [smul_sub, hn]
  push_cast at this ⊢
  rw [this]
  congr 1
  funext j
  ring

variable [Algebra AlgebraicNumbers3 ℂ]

theorem lattice_sub_of_label_symmetry {M : ℕ} (hNonzero : ∀ z, thetaSeries M τ z ≠ 0)
    (hper : ∀ z w, (∃ κ : ℂ, thetaSeries M τ z = κ • thetaSeries M τ w) ↔ IsComplexStructure τ M (z - w))
    {σ : ℂ ≃ₐ[AlgebraicNumbers3] ℂ} {z w w' : Fin g → ℂ} (h : HasLabelSymmetry τ M σ z w) (h' : HasLabelSymmetry τ M σ z w') :
    IsComplexStructure τ M (w - w') := by
  obtain ⟨κ, hκ⟩ := h
  obtain ⟨κ', hκ'⟩ := h'
  have hKappaNe : κ ≠ 0 := by
    rintro rfl
    apply hNonzero z
    funext c
    have := congrFun hκ c
    simp only [zero_smul, Pi.zero_apply] at this
    exact (map_eq_zero_iff σ σ.injective).1 this
  refine (hper w w').1 ⟨κ⁻¹ * κ', ?_⟩
  rw [mul_smul, ← hκ', hκ, smul_smul, inv_mul_cancel₀ hKappaNe, one_smul]

theorem balanced_map_equivariant {M : ℕ} {K : Type} [Field K] {A : AbelianVariety2 K} {a : K →+* AlgebraicNumbers3} {m : ℕ}
    {u : (Fin g → ℂ) →+ A.points2 ((algebraMap AlgebraicNumbers3 ℂ).comp a)} (hU : IsThetaUniformization A a τ m u) (hm : 0 < m)
    (hmM : m ∣ M) (hThetaNeM : ∀ z, thetaSeries M τ z ≠ 0)
    (hPropIff : ∀ z w, (∃ κ : ℂ, thetaSeries M τ z = κ • thetaSeries M τ w) ↔ IsComplexStructure τ M (z - w))
    (hThetaNe6 : ∀ z, thetaSeries 4 τ z ≠ 0)
    (hPropIffFour : ∀ z w, (∃ κ : ℂ, thetaSeries 4 τ z = κ • thetaSeries 4 τ w) ↔ IsComplexStructure τ 4 (z - w))
    (σ : ℂ ≃ₐ[AlgebraicNumbers3] ℂ) (hExists26 : ∀ z, ∃ w, HasLabelSymmetry τ M σ z w)
    (hsum : ∀ z₁ z₂ w₁ w₂, HasLabelSymmetry τ M σ z₁ w₁ → HasLabelSymmetry τ M σ z₂ w₂ → HasLabelSymmetry τ M σ (z₁ + z₂) (w₁ + w₂))
    (hScaleFour : ∀ z w, HasLabelSymmetry τ M σ z w → HasLabelSymmetry τ 4 σ ((4 : ℂ) • z) ((4 : ℂ) • w))
    (h : (σ : ℂ →+* ℂ).comp ((algebraMap AlgebraicNumbers3 ℂ).comp a) = (algebraMap AlgebraicNumbers3 ℂ).comp a)
    {z w : Fin g → ℂ} (hzw : HasLabelSymmetry τ M σ z w) : A.pointsMap2 (σ : ℂ →+* ℂ) h (u z) = u w := by
  choose W hW using hExists26
  have hHighZero : ∀ p, IsComplexStructure τ m p → u p = 0 := hU.high
  have hSymInvariant : ∀ z w, HasLabelSymmetry τ M σ z w → u w = u (W z) := fun z w h' => by
    rw [← sub_eq_zero, ← map_sub]
    exact hHighZero _ (lattice_of_dvd hmM (lattice_sub_of_label_symmetry hThetaNeM hPropIff h' (hW z)))
  let D : (Fin g → ℂ) →+ A.points2 ((algebraMap AlgebraicNumbers3 ℂ).comp a) :=
    AddMonoidHom.mk' (fun z => A.pointsMap2 (σ : ℂ →+* ℂ) h (u z) - u (W z)) fun z₁ z₂ => by
      simp only [map_add]
      rw [← hSymInvariant _ _ (hsum _ _ _ _ (hW z₁) (hW z₂)), map_add]
      abel
  have hD : ∀ z, m • D z = 0 := fun z => by
    obtain ⟨w', hw', h4⟩ := hU.exists_uniform_gram_eq σ h z
    have hp : IsComplexStructure τ 1 (w' - W z) :=
      lattice_one_of_four_smul_sub (lattice_sub_of_label_symmetry hThetaNe6 hPropIffFour h4 (hScaleFour _ _ (hW z)))
    show m • (A.pointsMap2 (σ : ℂ →+* ℂ) h (u z) - u (W z)) = 0
    rw [hw', ← map_sub, ← map_nsmul]
    exact hHighZero _ (lattice_nat_smul m hp)
  have hD0 : D z = 0 := by
    have hz : z = m • ((m : ℂ)⁻¹ • z) := by
      rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_inv_cancel₀ (by exact_mod_cast hm.ne'), one_smul]
    rw [hz, map_nsmul]
    exact hD _
  have : A.pointsMap2 (σ : ℂ →+* ℂ) h (u z) - u (W z) = 0 := hD0
  rw [sub_eq_zero] at this
  rw [this, hSymInvariant z w hzw]

end AbelianFunctionFieldInFixedField

open AbelianFunctionFieldInFixedField in
public theorem torsion_galois_compat_holds : thetaModelAssemblyStep := by
  intro hGalois hPointBounds hLinearMapSymm hRepr hStep35 hFixed hPAux hMain
  intro _ g M hM τ hEven hAlg E _ _ x hx Θ K _ _ A a m u G F _ _ j hT hU hmM hG hGHyp
  obtain ⟨hThetaNeM, hPropIff, hBound, -⟩ := hPointBounds g M hM τ hEven hAlg
  obtain ⟨hThetaNe6, hPropIffFour, -⟩ := hPointBounds g 4 (by norm_num) τ ⟨2, rfl⟩ hAlg
  obtain ⟨hReprFst, hReprSnd⟩ := hRepr g M hM τ hEven hAlg E x hx
  obtain ⟨hPsi, -, hψ⟩ := hPAux K A ((algebraMap AlgebraicNumbers3 ℂ).comp a)
  have hm : 0 < m := Nat.pos_of_dvd_of_pos hmM hM
  have hsum : ∀ σ z₁ z₂ w₁ w₂, HasLabelSymmetry τ M σ z₁ w₁ → HasLabelSymmetry τ M σ z₂ w₂ → HasLabelSymmetry τ M σ (z₁ + z₂) (w₁ + w₂) := by
    intro σ z₁ z₂ w₁ w₂ h₁ h₂
    let T : (Bool → Fin g → ℂ) →ₗ[ℂ] (Fin g → ℂ) :=
      { toFun := fun v => v false + v true
        map_add' := fun v v' => by simp only [Pi.add_apply]; abel
        map_smul' := fun c v => by simp only [Pi.smul_apply, smul_add, RingHom.id_apply] }
    exact hLinearMapSymm g M hM τ hEven hAlg g M τ Bool T hM hEven hAlg
      (fun v hWitness => lattice_add (hWitness false) (hWitness true)) σ (fun b => bif b then z₂ else z₁)
      (fun b => bif b then w₂ else w₁) (fun b => by cases b; exacts [h₁, h₂])
  have hScaleFour : ∀ σ z w, HasLabelSymmetry τ M σ z w → HasLabelSymmetry τ 4 σ ((4 : ℂ) • z) ((4 : ℂ) • w) := by
    intro σ z w h
    let T : (Unit → Fin g → ℂ) →ₗ[ℂ] (Fin g → ℂ) :=
      { toFun := fun v => (4 : ℂ) • v ()
        map_add' := fun v v' => smul_add _ _ _
        map_smul' := fun c v => by simp only [Pi.smul_apply, RingHom.id_apply]; exact smul_comm _ _ _ }
    exact hLinearMapSymm g M hM τ hEven hAlg g 4 τ Unit T (by norm_num) ⟨2, rfl⟩ hAlg
      (fun v hWitness => lattice_four_smul (hWitness ())) σ (fun _ => z) (fun _ => w) (fun _ => h)
  have hσ : ∀ σ : ℂ ≃ₐ[AlgebraicNumbers3] ℂ, (σ : ℂ →+* ℂ).comp ((algebraMap AlgebraicNumbers3 ℂ).comp a) = (algebraMap AlgebraicNumbers3 ℂ).comp a :=
    fun σ => RingHom.ext fun c => by simp
  have hgen : ∀ᶠ z in residual (Fin g → ℂ), (∃ ev : E →ₐ[AlgebraicNumbers3] ℂ, IsScaledThetaEvaluation τ x z ev) ∧
      ∀ O : A.toOver.left.Opens, Nonempty O → ⊤ ≤ (Additive.toMul (u z)).left ⁻¹ᵁ O := by
    refine Filter.Eventually.and ?_ ?_
    · rw [← (Homeomorph.funUnique Unit (Fin g → ℂ)).residual_map_eq]
      exact Filter.eventually_map.2 ((hReprSnd Unit).mono fun z ⟨ev, hWitness, _⟩ => ⟨ev (), hWitness ()⟩)
    · haveI := hPsi
      refine eventually_countable_forall.2 fun O => ?_
      by_cases hO : Nonempty O
      · exact (hU.dense O hO).mono fun z hz _ => hz
      · exact Filter.Eventually.of_forall fun z h => absurd h hO
  obtain ⟨z, ⟨ev, hWitness⟩, hd⟩ := (dense_of_mem_residual hgen).nonempty
  obtain ⟨hEvalMem, hLiftEq10, hEvalSpec⟩ := hψ (u z) hd
  let e : F →ₐ[AlgebraicNumbers3] ℂ := ev.comp j
  have hinj : Function.Injective e := (e : F →+* ℂ).injective
  haveI : Countable E := hReprFst
  haveI : Countable F := Function.Injective.countable (j : F →+* E).injective
  have key : ∀ σ : ℂ ≃ₐ[AlgebraicNumbers3] ℂ, (σ : ℂ →+* ℂ).comp hEvalMem = hEvalMem ↔ ∀ f, σ (e f) = e f := fun σ => by
    obtain ⟨w, hw⟩ := hBound σ z
    have hAux := balanced_map_equivariant hU hm hmM hThetaNeM hPropIff hThetaNe6 hPropIffFour σ (hBound σ) (hsum σ) (hScaleFour σ) (hσ σ) hw
    have h1 : (σ : ℂ →+* ℂ).comp hEvalMem = hEvalMem ↔ w - z ∈ u.ker := by
      rw [← hEvalSpec (σ : ℂ →+* ℂ) (hσ σ), hAux, AddMonoidHom.mem_ker, map_sub, sub_eq_zero]
    refine h1.trans ((hFixed g M hM τ hEven hAlg E x hx Θ (· ∈ u.ker) G z ev σ w hT hG hWitness hw).symm.trans ?_)
    constructor
    · intro h f
      exact h (j f) ((hGHyp (j f)).1 ⟨f, rfl⟩)
    · intro h y hy
      obtain ⟨f, rfl⟩ := (hGHyp y).2 hy
      exact h f
  have hrange : ∀ y, hEvalMem y ∈ e.range := fun y =>
    (AlgHom.mem_range e).2 ((hGalois F e).1 (hEvalMem y) fun σ hSigmaFix => RingHom.congr_fun ((key σ).2 hSigmaFix) y)
  let ψ : A.functionField2 →+* F :=
    (AlgEquiv.ofInjective e hinj).symm.toAlgHom.toRingHom.comp (hEvalMem.codRestrict e.range hrange)
  have he : ∀ y, e (ψ y) = hEvalMem y := fun y => by
    rw [← AlgEquiv.ofInjective_apply e hinj (ψ y)]
    show ((AlgEquiv.ofInjective e hinj) ((AlgEquiv.ofInjective e hinj).symm ⟨hEvalMem y, hrange y⟩) : ℂ) = hEvalMem y
    rw [AlgEquiv.apply_symm_apply]
  have hcomp : ψ.comp (algebraMap K A.functionField2) = (algebraMap AlgebraicNumbers3 F).comp a := by
    ext c
    apply hinj
    change e (ψ (algebraMap K A.functionField2 c)) = e (algebraMap AlgebraicNumbers3 F (a c))
    rw [he, AlgHom.commutes]
    exact RingHom.congr_fun hLiftEq10 c
  have hadj : IntermediateField.adjoin AlgebraicNumbers3 (Set.range ψ) = ⊤ := by
    refine eq_top_iff.2 fun f _ => ?_
    set Φ := IntermediateField.adjoin AlgebraicNumbers3 (Set.range ψ)
    haveI : Countable Φ := Subtype.countable
    obtain ⟨φ, hφ⟩ := (hGalois Φ (e.comp Φ.val)).1 (e f) fun σ hSigmaMem2 => by
      have hfix : (σ : ℂ →+* ℂ).comp hEvalMem = hEvalMem := RingHom.ext fun y => by
        have := hSigmaMem2 ⟨ψ y, IntermediateField.subset_adjoin _ _ ⟨y, rfl⟩⟩
        simp only [AlgHom.comp_apply, IntermediateField.val_mk, he] at this
        exact this
      exact (key σ).1 hfix f
    have : (φ : F) = f := hinj hφ
    exact this ▸ φ.2
  exact ⟨ψ, hMain K A.functionField2 F a ψ (fun y hy => ArithmeticCore.AbelianHeights2.integral_mem_range_algebraMap K A y hy) hcomp hadj⟩

end ArithmeticCore.AbelianHeights2.Dual
