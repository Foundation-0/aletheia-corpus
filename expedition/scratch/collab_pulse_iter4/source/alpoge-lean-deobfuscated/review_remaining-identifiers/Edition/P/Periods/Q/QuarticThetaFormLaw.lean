/- Reading edition
Builds quartic products of theta forms, proves they are holomorphic, periodic lattice
sections that never vanish together, and links Galois label symmetries to scalar relations
between form values.
-/

import P.Periods.A.ArithmeticThetaSystemHomomorphisms
import P.Periods.C.ConcreteEstimateInterfaces
import P.Periods.T.ThetaSectionRelationsAndOrbitHeights

namespace PeriodLatticeRealization.ConcreteEstimates

open Transcendence.K Torsion5 Matrix AbelianVarietyGalois CategoryTheory AlgebraicGeometry ArithmeticThetaSystem

namespace QuarticFormLawMatch

variable {K : ComplexSubfield} {A : AbelianVariety3 K} {e : AlgNumbers →+* ℂ} {m g k : ℕ} {c : importedCharts A.X (Fin m)}
  {u : (Fin g → ℂ) →+ CoordinateFamily A (e.comp (algebraMap K AlgNumbers))} (Z : ThetaCoordinateUniformization c u k)

def toProjectiveCoordCover4 (c : importedCharts A.X (Fin m)) : Torsion5.ProjectiveCoordCover A.X (Fin m) := ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩

theorem exists_form_ne_zero (a : V (Fin g)) : ∃ i, Z.form i a ≠ 0 := by
  obtain ⟨j, -, hj, -⟩ := Z.unitFactor2 a
  exact ⟨j, hj.ne_zero⟩

theorem exists_scalar_of_label_symmetry {σ : RingAut ℂ} {x x' : V (Fin g)} (h : Z.HasLabelSymmetry σ x x') :
    ∃ w : ℂ, w ≠ 0 ∧ ∀ i, σ (Z.form i x) = w * Z.form i x' := by
  have hx : (toProjectiveCoordCover4 c).FieldInequalityAt (specMap2 (σ : ℂ →+* ℂ) ≫ (Z.cover x).schemeHom) fun i => σ (Z.form i x) :=
    Torsion5.ProjectiveCoordCover.FieldInequalityAt.map (toProjectiveCoordCover4 c) (σ : ℂ →+* ℂ) (Z.unitFactor2 x)
  rw [← h] at hx
  obtain ⟨w, hw⟩ := (Torsion5.ProjectiveCoordCover.FieldInequalityAt.smul (toProjectiveCoordCover4 c) (Z.unitFactor2 x')).1 hx
  exact ⟨w, w.ne_zero, fun i => congrFun hw i⟩

theorem label_symmetry_of_scalar {σ : AbelianVarietyGalois.Invariant2 (e '' K)} {x x' : V (Fin g)} {w : ℂ} (w₀ : w ≠ 0)
    (h : ∀ i, σ.1 (Z.form i x) = w * Z.form i x') : Z.HasLabelSymmetry σ.1 x x' := by
  have fix : (σ.1 : ℂ →+* ℂ).comp (e.comp (algebraMap K AlgNumbers)) = e.comp (algebraMap K AlgNumbers) :=
    RingHom.ext fun z => σ.2 _ ⟨_, z.2, rfl⟩
  set Q := CoordinateFamily.map A (σ.1 : ℂ →+* ℂ) fix (Z.cover x)
  have hQ : Q.schemeHom = specMap2 (σ.1 : ℂ →+* ℂ) ≫ (Z.cover x).schemeHom := rfl
  have h₁ : (toProjectiveCoordCover4 c).FieldInequalityAt Q.schemeHom fun i => σ.1 (Z.form i x) :=
    hQ ▸ Torsion5.ProjectiveCoordCover.FieldInequalityAt.map (toProjectiveCoordCover4 c) (σ.1 : ℂ →+* ℂ) (Z.unitFactor2 x)
  have h₂ : (toProjectiveCoordCover4 c).FieldInequalityAt Q.schemeHom (Z.form · x') :=
    (Torsion5.ProjectiveCoordCover.FieldInequalityAt.smul (toProjectiveCoordCover4 c) h₁).2 ⟨(Units.mk0 w w₀)⁻¹, funext fun i => by
      simp [h i, Units.smul_def, w₀]⟩
  have e₁ : Q.hom = (Z.cover x').hom := Torsion5.ProjectiveCoordCover.FieldInequalityAt.ext (toProjectiveCoordCover4 c) h₂ (Z.unitFactor2 x')
  show (Z.cover x').schemeHom = _
  rw [← hQ]
  exact (congrArg (fun P => P.left) e₁).symm

theorem ex_four_mul_eq_pow (s : ℝ) : ex ((((2 ^ 2 : ℕ) : ℝ) : ℂ) * (s : ℂ)) = ex (s : ℂ) ^ 4 := by
  simp only [ex, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem mul30 {Ω : Matrix (Fin g) (Fin g) ℂ} {d d' : ℝ} {F G : V (Fin g) → ℂ} (hF : IsHolomorphicAtIdentity Ω d F) (hG : IsHolomorphicAtIdentity Ω d' G) :
    IsHolomorphicAtIdentity Ω (d + d') (F * G) := by
  obtain ⟨f, hf, e⟩ := hF
  obtain ⟨f', hf', e'⟩ := hG
  refine ⟨f * f', hf.mul hf', fun a => ?_⟩
  rw [Pi.mul_apply, Pi.mul_apply, e, e']
  simp only [ex, Complex.ofReal_add, add_mul, mul_add, Complex.exp_add]
  ring

theorem holomorphic_comp_neg {Ω : Matrix (Fin g) (Fin g) ℂ} {d : ℝ} {F : V (Fin g) → ℂ} (hF : IsHolomorphicAtIdentity Ω d F) :
    IsHolomorphicAtIdentity Ω d fun a => F (-a) := by
  obtain ⟨f, hf, e⟩ := hF
  have hc (x : Fin g → ℝ) : hcLe2 (-x) = -hcLe2 x := funext fun i => by simp [hcLe2]
  have hp (a : V (Fin g)) : remaining_condition Ω (-a) = -remaining_condition Ω a := by simp [remaining_condition, hc, mulVec_neg]; abel
  refine ⟨fun z => f (-z), hf.comp differentiable_id.neg, fun a => ?_⟩
  show F (-a) = _
  rw [e, hp, Prod.fst_neg, hc, neg_dotProduct, dotProduct_neg, neg_neg]

theorem quartic_product_holomorphic (i : Fin 4 → Fin m) : IsHolomorphicAtIdentity Z.Ω ((2 ^ 2 : ℕ) : ℝ) (Z.fourFormProduct i) := by
  have h := mul30 (mul30 (Z.isSection4 (i 0)) (holomorphic_comp_neg (Z.isSection4 (i 1))))
    (mul30 (Z.isSection4 (i 2)) (holomorphic_comp_neg (Z.isSection4 (i 3))))
  convert h using 1 <;> first | rfl | norm_num

theorem quartic_product_periodic {b : V (Fin g)} (hb : Z.cover b = 0) (i : Fin 4 → Fin m) :
    translateWitt ((2 ^ 2 : ℕ) : ℝ) b (Z.fourFormProduct i) = Z.fourFormProduct i := by
  obtain ⟨χ, hχ⟩ := Z.periodic b hb
  obtain ⟨χ', hχ'⟩ := Z.periodic (-b) (by rw [map_neg, hb, neg_zero])
  have plus (j x) : ex ((sym b x : ℝ) : ℂ) * Z.form j (x + b) = χ * Z.form j x := by
    simpa [translateWitt] using congrFun (hχ j) x
  have minus (j x) : ex ((sym b x : ℝ) : ℂ) * Z.form j (-(x + b)) = χ' * Z.form j (-x) := by
    have := congrFun (hχ' j) (-x)
    simp only [translateWitt, Pi.smul_apply, smul_eq_mul, Complex.ofReal_one, one_mul] at this
    rw [show sym (-b) (-x) = sym b x by simp [sym], show -x + -b = -(x + b) by abel] at this
    exact this
  have one : χ * χ' = 1 := by
    obtain ⟨j, hj⟩ := exists_form_ne_zero Z 0
    have h₁ := plus j (-b)
    have h₂ := congrFun (hχ' j) 0
    simp only [translateWitt, Pi.smul_apply, smul_eq_mul, Complex.ofReal_one, one_mul, zero_add, neg_add_cancel] at h₁ h₂
    have s₀ : sym b (-b) = 0 := by simp [sym, dotProduct_comm]
    have s₁ : sym (-b) 0 = 0 := by simp [sym]
    rw [s₀, Complex.ofReal_zero] at h₁
    rw [s₁, Complex.ofReal_zero] at h₂
    simp only [ex, mul_zero, Complex.exp_zero, one_mul] at h₁ h₂
    have : (χ * χ') * Z.form j 0 = 1 * Z.form j 0 := by rw [one_mul]; nth_rw 2 [h₁]; rw [h₂]; ring
    exact mul_right_cancel₀ hj this
  funext x
  simp only [translateWitt, ThetaCoordinateUniformization.fourFormProduct]
  rw [ex_four_mul_eq_pow]
  have e₁ := plus (i 0) x
  have e₂ := minus (i 1) x
  have e₃ := plus (i 2) x
  have e₄ := minus (i 3) x
  calc ex ((sym b x : ℝ) : ℂ) ^ 4 * (Z.form (i 0) (x + b) * Z.form (i 1) (-(x + b)) *
        (Z.form (i 2) (x + b) * Z.form (i 3) (-(x + b))))
      = (ex ((sym b x : ℝ) : ℂ) * Z.form (i 0) (x + b)) * (ex ((sym b x : ℝ) : ℂ) * Z.form (i 1) (-(x + b))) *
        ((ex ((sym b x : ℝ) : ℂ) * Z.form (i 2) (x + b)) * (ex ((sym b x : ℝ) : ℂ) * Z.form (i 3) (-(x + b)))) := by
        ring
    _ = (χ * χ') ^ 2 * (Z.form (i 0) x * Z.form (i 1) (-x) * (Z.form (i 2) x * Z.form (i 3) (-x))) := by
        rw [e₁, e₂, e₃, e₄]; ring
    _ = _ := by rw [one, one_pow, one_mul]

theorem quartic_product_lattice_section {X : ArithmeticThetaSystem g k (AbelianVarietyGalois.Invariant2 (e '' K))} (hX : Z.IsLaw2 X) (i : Fin 4 → Fin m) :
    IsLatticeSection X.Ω X.lattice (2 ^ 2) (Z.fourFormProduct i) := by
  refine ⟨by rw [hX.period]; exact_mod_cast quartic_product_holomorphic Z i, fun l hl => ?_⟩
  have : withTensor l ∈ X.periodLattice3 := (ArithmeticThetaSystem.mem_periodLattice_iff5 (X := X)).2 ⟨l, hl, rfl⟩
  exact_mod_cast quartic_product_periodic Z ((hX.periods _).1 this) i

theorem exists_quartic_ne_zero2 (a : V (Fin g)) : ∃ i, Z.fourFormProduct i a ≠ 0 := by
  obtain ⟨j, hj⟩ := exists_form_ne_zero Z a
  obtain ⟨j', hj'⟩ := exists_form_ne_zero Z (-a)
  exact ⟨![j, j', j, j'], by simp [ThetaCoordinateUniformization.fourFormProduct, hj, hj']⟩

theorem exists_scalar_of_product_eq {ι : Type} {s t x y : ι → ℂ} {κ : ℂ} (hKappaNe6 : κ ≠ 0) (hx : ∃ i, x i ≠ 0)
    (hy : ∃ j, y j ≠ 0) (h : ∀ i j i' j', s i * t j * (s i' * t j') = κ * (x i * y j * (x i' * y j'))) :
    ∃ w : ℂ, w ≠ 0 ∧ ∀ i, s i = w * x i := by
  obtain ⟨i₀, hi₀⟩ := hx
  obtain ⟨j₀, hTj0⟩ := hy
  have st : s i₀ * t j₀ ≠ 0 := fun z => by
    have := h i₀ j₀ i₀ j₀
    rw [z, zero_mul, eq_comm] at this
    exact mul_ne_zero hKappaNe6 (mul_ne_zero (mul_ne_zero hi₀ hTj0) (mul_ne_zero hi₀ hTj0)) this
  have t₀ : t j₀ ≠ 0 := right_ne_zero_of_mul st
  have s₀ : s i₀ ≠ 0 := left_ne_zero_of_mul st
  refine ⟨κ * (x i₀ * y j₀ * y j₀) / (s i₀ * t j₀ * t j₀),
    div_ne_zero (mul_ne_zero hKappaNe6 (mul_ne_zero (mul_ne_zero hi₀ hTj0) hTj0)) (mul_ne_zero st t₀), fun i => ?_⟩
  have := h i j₀ i₀ j₀
  field_simp
  linear_combination this

theorem embed_neg (b : RatCharSpace (Fin g)) : withTensor (-b) = -withTensor b := by ext <;> simp [withTensor]

theorem exists_scalar_conj_action {X : ArithmeticThetaSystem g k (AbelianVarietyGalois.Invariant2 (e '' K))} (hX : Z.IsLaw2 X) (σ : AbelianVarietyGalois.Invariant2 (e '' K))
    {a a' : RatCharSpace (Fin g)} (h : X.action σ a = a') :
    ∃ w : ℂ, ∀ i, σ.1 (Z.fourFormProduct i (withTensor a)) = w * Z.fourFormProduct i (withTensor a') := by
  have h₁ := (hX.action σ a a').1 h
  have h₂ := (hX.action σ (-a) (-a')).1 (by rw [QuotientAddGroup.mk_neg, map_neg, h, QuotientAddGroup.mk_neg])
  rw [embed_neg, embed_neg] at h₂
  obtain ⟨w, -, hw⟩ := exists_scalar_of_label_symmetry Z h₁
  obtain ⟨w', -, hw'⟩ := exists_scalar_of_label_symmetry Z h₂
  refine ⟨w ^ 2 * w' ^ 2, fun i => ?_⟩
  simp only [ThetaCoordinateUniformization.fourFormProduct, map_mul, hw, hw']
  ring

theorem isSection2 {Γ : Subgroup (RingAut ℂ)} {X : ArithmeticThetaSystem g k Γ} {q : ℕ} {F : V (Fin g) → ℂ}
    (h : IsLatticeSection X.Ω X.lattice q F) : IsWeightedAutomorphic (2 * k) X.Ω q F := by
  refine ⟨h.1, fun l => ?_⟩
  let m : RatCharSpace (Fin g) := (fun i => l.1 i, fun i => l.2 i)
  have hm : m ∈ intLattice (Fin g) := ⟨fun i _ => ⟨l.1 i, by simp [m]⟩, fun i _ => ⟨l.2 i, by simp [m]⟩⟩
  have e : ((2 * k : ℕ) : ℝ) • localShiftPoint l = withTensor (2 • k • m) := by
    ext <;> simp [withTensor, localShiftPoint, m, mul_assoc]
  rw [e]
  exact h.2 _ (X.lattice.nsmul_mem (X.exponent m hm) 2)

theorem exists_conj_scalar {X : ArithmeticThetaSystem g k (AbelianVarietyGalois.Invariant2 (e '' K))} (hX : Z.IsLaw2 X) (σ : AbelianVarietyGalois.Invariant2 (e '' K)) :
    ∃ d : ℂ, d ≠ 0 ∧ ∀ i, ConjugateOnRationalClasses σ.1 (X.action σ) (Z.fourFormProduct i) (d • Z.fourFormProduct i) := by
  have key (i : Fin 4 → Fin m) : ∃ F', IsLatticeSection X.Ω X.lattice (2 ^ 2) F' ∧
      ConjugateOnRationalClasses σ.1 (X.action σ) (Z.fourFormProduct i) F' :=
    exists_conjugate_section σ two_ne_zero even_two (quartic_product_lattice_section Z hX i)
  choose P' hP' commAux using key
  have cross (x : V (Fin g)) (hx : IsRat x) (i i' : Fin 4 → Fin m) :
      P' i x * Z.fourFormProduct i' x = P' i' x * Z.fourFormProduct i x := by
    obtain ⟨a', rfl⟩ := exists_rational_eq hx
    obtain ⟨n, n₀, hn⟩ := X.exists_nsmul_mem a'
    obtain ⟨a, ha, hd⟩ := exists_labelSymmetry_preimage (X := X) σ (n := 2 * n) (by positivity) a'
    have act : X.action σ a = a' := by
      simpa [HasLabelSymmetry] using ArithmeticThetaSystem.HasLabelSymmetry.of_dvd3 (X := X) (by positivity) (one_dvd _) ha
    obtain ⟨w, hw⟩ := exists_scalar_conj_action Z hX σ act
    rw [← conj_eval_of_section (hP' i) (commAux i) n₀ (hd n hn) ha, ← conj_eval_of_section (hP' i') (commAux i') n₀ (hd n hn) ha,
      hw, hw]
    ring
  obtain ⟨d, hd⟩ := IsWeightedAutomorphic.exists_scalar_proportional X.siegelProof (mul_ne_zero two_ne_zero X.ne_zero)
    (fun i => isSection2 (quartic_product_lattice_section Z hX i)) (fun i => isSection2 (hP' i)) (exists_quartic_ne_zero2 Z) cross
  refine ⟨d, fun d₀ => ?_, fun i => ?_⟩
  · obtain ⟨i, hi⟩ := exists_quartic_ne_zero2 Z 0
    have z := conj_eq_zero_iff (hP' i) (commAux i) (a := 0) (a' := 0) (by simp)
    rw [withTensor_zero, hd, d₀, zero_smul] at z
    exact hi (z.1 rfl)
  · have := commAux i
    rwa [hd, Pi.smul_apply] at this

theorem label_symmetry_of_packed_masks {X : ArithmeticThetaSystem g k (AbelianVarietyGalois.Invariant2 (e '' K))} (hX : Z.IsLaw2 X) {σ : AbelianVarietyGalois.Invariant2 (e '' K)}
    {a a' : V (Fin g)} (h : X.ValuesConjugate σ a a') : Z.HasLabelSymmetry σ.1 a a' := by
  obtain ⟨d, d₀, hd⟩ := exists_conj_scalar Z hX σ
  obtain ⟨κ, hKappaNe6, hκ⟩ := h 2 two_ne_zero even_two
  have e₁ (i : Fin 4 → Fin m) : σ.1 (Z.fourFormProduct i a) = κ * d * Z.fourFormProduct i a' := by
    rw [hκ _ _ (quartic_product_lattice_section Z hX i)
      ((latticeSectionSpace X.Ω X.lattice (2 ^ 2)).smul_mem d (quartic_product_lattice_section Z hX i)) (hd i), Pi.smul_apply,
      smul_eq_mul, mul_assoc]
  obtain ⟨w, w₀, hw⟩ := exists_scalar_of_product_eq (s := fun j => σ.1 (Z.form j a)) (t := fun j => σ.1 (Z.form j (-a)))
    (x := (Z.form · a')) (y := (Z.form · (-a'))) (mul_ne_zero hKappaNe6 d₀) (exists_form_ne_zero Z a')
    (exists_form_ne_zero Z (-a')) fun i j i' j' => by
      simpa [ThetaCoordinateUniformization.fourFormProduct, map_mul] using e₁ ![i, j, i', j']
  exact label_symmetry_of_scalar Z w₀ hw

end QuarticFormLawMatch

open QuarticFormLawMatch in
theorem quartic_law_of_components : ThetaSpanEmbedding → ExistsPackedMaskImage → PackedMaskCompatible → QuarticFormLawMatch := by
  intro _ hex hAux K _ A e m c U t u _ k Z X hX
  refine ⟨⟨two_ne_zero, even_two, quartic_product_lattice_section Z hX, ⊤, by simp, fun σ _ => exists_conj_scalar Z hX σ⟩,
    exists_quartic_ne_zero2 Z, fun σ a a' => ⟨label_symmetry_of_packed_masks Z hX, fun h => ?_⟩⟩
  obtain ⟨a'', h''⟩ := hex _ _ _ X σ a
  refine ((hAux _ _ _ X σ).1 a a'' a a' h'' (by simp)).2 ?_
  rw [hX.periods, map_sub, sub_eq_zero]
  exact CoordinateFamily.ext (h.trans (label_symmetry_of_packed_masks Z hX h'').symm)

end PeriodLatticeRealization.ConcreteEstimates
