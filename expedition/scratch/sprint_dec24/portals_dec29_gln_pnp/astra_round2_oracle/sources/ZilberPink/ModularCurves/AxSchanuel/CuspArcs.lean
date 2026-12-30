import Mathlib
import ZilberPink.ModularCurves.AxSchanuel.Statements
import ZilberPink.ModularCurves.AxSchanuel.LieSubalgebra
import ZilberPink.ModularCurves.AxSchanuel.ArcVectorField
import ZilberPink.ModularCurves.AxSchanuel.ProjectionSurjective
import ZilberPink.ModularCurves.LocalBranches.UpperHalfPlane

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves.I.DerivationLieAlgebra

open Filter Topology Metric
open scoped MatrixGroups

noncomputable section

theorem countable_SL : Countable SL(2, ℤ) := by
  have : Countable (Matrix (Fin 2) (Fin 2) ℤ) := inferInstanceAs (Countable (Fin 2 → Fin 2 → ℤ))
  exact Function.Injective.countable (f := fun g : SL(2, ℤ) => (g : Matrix (Fin 2) (Fin 2) ℤ))
    Subtype.val_injective

theorem hc_isOpen : IsOpen ZilberPinkModularCurves.UpperHalfPlaneSet₅ := by
  show IsOpen {u : ℂ | 0 < u.im}
  exact isOpen_lt continuous_const Complex.continuous_im

theorem not_countable_open {O : Set ℂ} (h : IsOpen O) (hne : O.Nonempty) : ¬ O.Countable :=
  fun hc => (h.measure_pos MeasureTheory.volume hne).ne' (hc.measure_zero MeasureTheory.volume)

theorem moebiusActionComplex_mem_upperHalfPlaneSet (g : SL(2, ℤ)) {z : ℂ} (hz : z ∈ ZilberPinkModularCurves.UpperHalfPlaneSet₅) : ZilberPinkModularCurves.moebiusActionComplex g z ∈ ZilberPinkModularCurves.UpperHalfPlaneSet₅ := by
  let τ : UpperHalfPlane := ⟨z, hz⟩
  show ZilberPinkModularCurves.moebiusActionComplex g (τ : ℂ) ∈ ZilberPinkModularCurves.UpperHalfPlaneSet₅
  rw [ZilberPinkModularCurves.I.mobius_eq_coe_smul]
  exact (g • τ).2

theorem mobius_mul₂ (g h : SL(2, ℤ)) {z : ℂ} (hz : z ∈ ZilberPinkModularCurves.UpperHalfPlaneSet₅) :
    ZilberPinkModularCurves.moebiusActionComplex (g * h) z = ZilberPinkModularCurves.moebiusActionComplex g (ZilberPinkModularCurves.moebiusActionComplex h z) := by
  let τ : UpperHalfPlane := ⟨z, hz⟩
  show ZilberPinkModularCurves.moebiusActionComplex (g * h) (τ : ℂ) = ZilberPinkModularCurves.moebiusActionComplex g (ZilberPinkModularCurves.moebiusActionComplex h (τ : ℂ))
  rw [ZilberPinkModularCurves.I.mobius_eq_coe_smul, ZilberPinkModularCurves.I.mobius_eq_coe_smul, ZilberPinkModularCurves.I.mobius_eq_coe_smul, mul_smul]

theorem mobius_one_apply (z : ℂ) : ZilberPinkModularCurves.moebiusActionComplex 1 z = z := by
  simp [ZilberPinkModularCurves.moebiusActionComplex]

theorem mobius_mobius_inv (h : SL(2, ℤ)) {w : ℂ} (hw : w ∈ ZilberPinkModularCurves.UpperHalfPlaneSet₅) : ZilberPinkModularCurves.moebiusActionComplex h (ZilberPinkModularCurves.moebiusActionComplex h⁻¹ w) = w := by
  rw [← mobius_mul₂ _ _ hw, mul_inv_cancel, mobius_one_apply]

theorem continuousOn_mobius (g : SL(2, ℤ)) : ContinuousOn (ZilberPinkModularCurves.moebiusActionComplex g) ZilberPinkModularCurves.UpperHalfPlaneSet₅ := by
  unfold ZilberPinkModularCurves.moebiusActionComplex
  apply ContinuousOn.div (by fun_prop) (by fun_prop)
  intro z hz
  exact denom_ne g hz

theorem beta_cont {n : ℕ} (P : ZilberPinkModularCurves.Piece n) (k : Fin n) :
    ContinuousOn (fun u => P.β u k) ZilberPinkModularCurves.UpperHalfPlaneSet₅ := by
  have hee : Continuous ZilberPinkModularCurves.ee := by
    unfold ZilberPinkModularCurves.ee
    fun_prop
  have h2 : ContinuousOn (fun u => P.φ k (ZilberPinkModularCurves.ee u)) ZilberPinkModularCurves.UpperHalfPlaneSet₅ :=
    (P.diff k).continuousOn.comp hee.continuousOn (fun u hu => ZilberPinkModularCurves.P.LocalBranches.expTwoPiI_mem_ball₂ hu)
  show ContinuousOn (fun u => (P.e k : ℂ) * u + P.φ k (ZilberPinkModularCurves.ee u)) ZilberPinkModularCurves.UpperHalfPlaneSet₅
  exact (by fun_prop : Continuous fun u : ℂ => (P.e k : ℂ) * u).continuousOn.add h2

theorem arc_cont {n : ℕ} (γ : Fin n → SL(2, ℤ)) (P : ZilberPinkModularCurves.Piece n) (i : Fin n) :
    ContinuousOn (fun u => ZilberPinkModularCurves.I.arcOf γ P u i) ZilberPinkModularCurves.UpperHalfPlaneSet₅ := by
  show ContinuousOn (fun u => ZilberPinkModularCurves.moebiusActionComplex (γ i) (P.β u i)) ZilberPinkModularCurves.UpperHalfPlaneSet₅
  exact (continuousOn_mobius (γ i)).comp (beta_cont P i)
    (fun u hu => ZilberPinkModularCurves.P.LocalBranches.beta_mem_Hc P hu i)

theorem cusp_arc (hJ1 : ZilberPinkModularCurves.P.J1) (hP4b : ZilberPinkModularCurves.P.P4b) (h1c : ZilberPinkModularCurves.I.I1c) (h2 : ZilberPinkModularCurves.I.I2)
    {n : ℕ} (X : ZilberPinkModularCurves.I.Setup n) (i : Fin n) (hi : i ∈ X.S0) (h : SL(2, ℤ)) :
    ∃ (γ : Fin n → SL(2, ℤ)) (P : ZilberPinkModularCurves.Piece n) (m : ℤ), ZilberPinkModularCurves.Over P X.C ∧
      ZilberPinkModularCurves.I.Good X.α0 (ZilberPinkModularCurves.I.arcOf γ P) ∧ 0 < P.e i ∧ γ i = h * ModularGroup.T ^ m := by
  classical
  have hiS : i ∈ X.C.S := X.S0_sub hi
  obtain ⟨Y, B, hBfin, hBover, hBcov, -⟩ := hP4b n X.C i hiS
  let U : Set ℂ := ZilberPinkModularCurves.UpperHalfPlaneSet₅ ∩ ZilberPinkModularCurves.moebiusActionComplex h⁻¹ ⁻¹' {w | Y < w.im}
  have hUo : IsOpen U := (continuousOn_mobius h⁻¹).isOpen_inter_preimage hc_isOpen
    (isOpen_lt continuous_const Complex.continuous_im)
  let t : ℂ := ((|Y| + 1 : ℝ) : ℂ) * Complex.I
  have ht : t ∈ ZilberPinkModularCurves.UpperHalfPlaneSet₅ := by
    show 0 < t.im
    simp only [t, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_one, zero_mul, add_zero]
    positivity
  have hw0 : ZilberPinkModularCurves.moebiusActionComplex h t ∈ U := by
    refine ⟨moebiusActionComplex_mem_upperHalfPlaneSet h ht, ?_⟩
    show Y < (ZilberPinkModularCurves.moebiusActionComplex h⁻¹ (ZilberPinkModularCurves.moebiusActionComplex h t)).im
    rw [← mobius_mul₂ _ _ ht, inv_mul_cancel, mobius_one_apply]
    simp only [t, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_one, zero_mul, add_zero]
    linarith [le_abs_self Y]
  have hcl := h2 n X i hiS (moebiusActionComplex_mem_upperHalfPlaneSet h ht)
  obtain ⟨z, hzU, hz⟩ := mem_closure_iff.1 hcl U hUo hw0
  simp only [Set.mem_iUnion, Set.mem_image] at hz
  obtain ⟨α, ⟨hαarc, hαgood⟩, u0, hu0, rfl⟩ := hz
  obtain ⟨γα, Pα, hPαover, rfl⟩ := hαarc
  let O : Set ℂ := ZilberPinkModularCurves.UpperHalfPlaneSet₅ ∩ (fun v => ZilberPinkModularCurves.I.arcOf γα Pα v i) ⁻¹' U
  have hOo : IsOpen O := (arc_cont γα Pα i).isOpen_inter_preimage hc_isOpen hUo
  have hOunc : ¬ O.Countable := not_countable_open hOo ⟨u0, hu0, hzU⟩
  have hdec : ∀ v ∈ O, ∃ x : (Fin n → SL(2, ℤ)) × B,
      x.1 i ∈ Subgroup.zpowers ModularGroup.T ∧ ∃ v' ∈ ZilberPinkModularCurves.UpperHalfPlaneSet₅,
        ZilberPinkModularCurves.I.arcOf (Function.update x.1 i (h * x.1 i)) x.2.1 v' = ZilberPinkModularCurves.I.arcOf γα Pα v := by
    intro v hv
    have hvH : v ∈ ZilberPinkModularCurves.UpperHalfPlaneSet₅ := hv.1
    have ha : ∀ k, ZilberPinkModularCurves.I.arcOf γα Pα v k ∈ ZilberPinkModularCurves.UpperHalfPlaneSet₅ :=
      fun k => moebiusActionComplex_mem_upperHalfPlaneSet _ (ZilberPinkModularCurves.P.LocalBranches.beta_mem_Hc Pα hvH k)
    let z' : Fin n → ℂ :=
      Function.update (ZilberPinkModularCurves.I.arcOf γα Pα v) i (ZilberPinkModularCurves.moebiusActionComplex h⁻¹ (ZilberPinkModularCurves.I.arcOf γα Pα v i))
    have hz' : ∀ k, z' k ∈ ZilberPinkModularCurves.UpperHalfPlaneSet₅ := by
      intro k
      by_cases hk : k = i
      · rw [hk]
        simp only [z', Function.update_self]
        exact moebiusActionComplex_mem_upperHalfPlaneSet _ (ha i)
      · simp only [z', Function.update_of_ne hk]
        exact ha k
    have hjz : ZilberPinkModularCurves.modularJTuple₂ z' = ZilberPinkModularCurves.modularJTuple₂ (Pα.β v) := by
      funext k
      by_cases hk : k = i
      · rw [hk]
        simp only [ZilberPinkModularCurves.modularJTuple₂, z', Function.update_self]
        rw [ZilberPinkModularCurves.P.LocalBranches.jInvariant_moebius hJ1 _ (ha i)]
        exact ZilberPinkModularCurves.P.LocalBranches.jInvariant_moebius hJ1 _ (ZilberPinkModularCurves.P.LocalBranches.beta_mem_Hc Pα hvH i)
      · simp only [ZilberPinkModularCurves.modularJTuple₂, z', Function.update_of_ne hk]
        exact ZilberPinkModularCurves.P.LocalBranches.jInvariant_moebius hJ1 _ (ZilberPinkModularCurves.P.LocalBranches.beta_mem_Hc Pα hvH k)
    have hzV : ZilberPinkModularCurves.modularJTuple₂ z' ∈ X.C.V := by
      rw [hjz]
      exact hPαover.1 v hvH
    have hzY : Y < (z' i).im := by
      simp only [z', Function.update_self]
      exact hv.2.2
    obtain ⟨β, hβ, u', hu', γ', hγ', hzeq⟩ := hBcov z' hz' hzV hzY
    have hu'H : u' ∈ ZilberPinkModularCurves.UpperHalfPlaneSet₅ := ZilberPinkModularCurves.R_subset_Hc hu'
    refine ⟨(γ', ⟨β, hβ⟩), hγ', u', hu'H, ?_⟩
    funext k
    have e1 : z' k = ZilberPinkModularCurves.moebiusActionComplex (γ' k) (β.β u' k) := congrFun hzeq k
    by_cases hk : k = i
    · rw [hk] at e1 ⊢
      simp only [z', Function.update_self] at e1
      show ZilberPinkModularCurves.moebiusActionComplex (Function.update γ' i (h * γ' i) i) (β.β u' i) = ZilberPinkModularCurves.I.arcOf γα Pα v i
      rw [Function.update_self, mobius_mul₂ _ _ (ZilberPinkModularCurves.P.LocalBranches.beta_mem_Hc β hu'H i), ← e1,
        mobius_mobius_inv h (ha i)]
    · simp only [z', Function.update_of_ne hk] at e1
      show ZilberPinkModularCurves.moebiusActionComplex (Function.update γ' i (h * γ' i) k) (β.β u' k) = ZilberPinkModularCurves.I.arcOf γα Pα v k
      rw [Function.update_of_ne hk, ← e1]
  have : Countable SL(2, ℤ) := countable_SL
  have : Countable B := hBfin.countable.to_subtype
  obtain ⟨x0, -⟩ := hdec u0 ⟨hu0, hzU⟩
  have : Nonempty ((Fin n → SL(2, ℤ)) × B) := ⟨x0⟩
  let spec : ℂ → (Fin n → SL(2, ℤ)) × B → Prop := fun v x =>
    x.1 i ∈ Subgroup.zpowers ModularGroup.T ∧ ∃ v' ∈ ZilberPinkModularCurves.UpperHalfPlaneSet₅,
      ZilberPinkModularCurves.I.arcOf (Function.update x.1 i (h * x.1 i)) x.2.1 v' = ZilberPinkModularCurves.I.arcOf γα Pα v
  let pick : ℂ → (Fin n → SL(2, ℤ)) × B := fun v =>
    if hv : ∃ x, spec v x then Classical.choose hv else Classical.arbitrary _
  have hpick : ∀ v ∈ O, spec v (pick v) := by
    intro v hv
    have hex : ∃ x, spec v x := hdec v hv
    simp only [pick, dif_pos hex]
    exact Classical.choose_spec hex
  let A : (Fin n → SL(2, ℤ)) × B → ℂ → Fin n → ℂ := fun x =>
    ZilberPinkModularCurves.I.arcOf (Function.update x.1 i (h * x.1 i)) x.2.1
  have hA : ∀ x, ZilberPinkModularCurves.I.IsArc X.C (A x) := fun x => ⟨_, x.2.1, (hBover x.2.1 x.2.2).1, rfl⟩
  have hcount := h1c n X.C X.α0 (ZilberPinkModularCurves.I.arcOf γα Pα) ⟨i, hiS⟩ ⟨γα, Pα, hPαover, rfl⟩ hαgood
    ((Fin n → SL(2, ℤ)) × B) A hA ∅ O pick Set.countable_empty (fun v hv => hv.1)
    (fun v hv _ => (hpick v hv).2)
  obtain ⟨v, hvO, hvgood⟩ : ∃ v ∈ O, ZilberPinkModularCurves.I.Good X.α0 (A (pick v)) := by
    by_contra hcon
    push Not at hcon
    apply hOunc
    refine Set.Countable.mono ?_ hcount
    intro v hv
    exact ⟨hv, Or.inr (hcon v hv)⟩
  obtain ⟨hT, -⟩ := hpick v hvO
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 hT
  refine ⟨Function.update (pick v).1 i (h * (pick v).1 i), (pick v).2.1, m,
    (hBover _ (pick v).2.2).1, hvgood, (hBover _ (pick v).2.2).2, ?_⟩
  rw [Function.update_self, hm]

end

end ZilberPinkModularCurves.I.DerivationLieAlgebra

namespace ZilberPinkModularCurves.I

open scoped MatrixGroups

theorem cuspArcs_of_density (hJ1 : ZilberPinkModularCurves.P.J1) (hP4b : ZilberPinkModularCurves.P.P4b) (h1c : ZilberPinkModularCurves.I.I1c) (h2 : ZilberPinkModularCurves.I.I2) :
    ZilberPinkModularCurves.I.I3d := by
  intro n X i hi
  constructor
  · obtain ⟨γ, P, m, hov, hg, he, hγ⟩ := DerivationLieAlgebra.cusp_arc hJ1 hP4b h1c h2 X i hi 1
    refine ⟨γ, P, hov, hg, (P.e i : ℚ), by exact_mod_cast he, ?_⟩
    simp only [ZilberPinkModularCurves.I.xiArc]
    rw [hγ, one_mul, ModularGroup.coe_T_zpow]
    ext j
    fin_cases j <;> simp [ZilberPinkModularCurves.I.sq]
  · obtain ⟨γ, P, m, hov, hg, he, hγ⟩ :=
      DerivationLieAlgebra.cusp_arc hJ1 hP4b h1c h2 X i hi ModularGroup.S
    refine ⟨γ, P, hov, hg, (P.e i : ℚ), by exact_mod_cast he, ?_⟩
    simp only [ZilberPinkModularCurves.I.xiArc]
    rw [hγ, Matrix.SpecialLinearGroup.coe_mul,
      ModularGroup.coe_S, ModularGroup.coe_T_zpow]
    ext j
    fin_cases j <;> simp [ZilberPinkModularCurves.I.sq, Matrix.mul_apply, Fin.sum_univ_two]

theorem projectionSurjective_of_cuspArcs (h3d : ZilberPinkModularCurves.I.I3d) : ZilberPinkModularCurves.I.I3e :=
  ZilberPinkModularCurves.I.projectionSurjective_of_lieSubalgebra ZilberPinkModularCurves.I.lieSubalgebra_holds ZilberPinkModularCurves.I.arcVectorField_mem_holds h3d

end ZilberPinkModularCurves.I
