/- Reading edition
Bounds heights of pairwise coordinate products and entries of symplectic block products,
transfers row-span bounds through rational actions, and combines these estimates into
mixed bounds from normalizer data.
-/

import P.MixedShimura.P.ParabolicNormalizerCharacterization
import P.MixedShimura.H.HeightsOfThetaValueVectors

set_option autoImplicit false
noncomputable section
namespace MixedShimura2.MixedArithmeticBounds
open Matrix Complex NumberField Siegel2 Siegel2.ThetaAndLieBounds
open MixedShimura2.Special2 (beta2 depth4 projectiveHeight coordinateRatio ht specializationData4 GlobalSections2)
open ThetaMatrixArithmetic (IntLatticeEnd queryKey)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem proj_height_products_le (h0 : GlobalSections2) {κ : Type} [Fintype κ] {k : Special2.ComplexSubfield} [NumberField k] {x : κ → ℂ} (ne : x ≠ 0) {y : κ × κ → k}
    (hy : ∀ i, (y i : ℂ) = coordinateRatio x i) : 0 ≤ ht y ∧ projectiveHeight (coordinateRatio x) ≤ 2 * Fintype.card (κ × κ) * ht y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ne
  refine ⟨(Real.sInf_nonneg fun t h => ((h0.1 _ x).1 t h).2).trans ((h0.1 _ x).2.2.2 k y ne hy).1,
    ((h0.1 _ (coordinateRatio x)).2.2.2 k (fun p => y p.1 / y p.2) (Function.ne_iff.2 ⟨(i, i), div_ne_zero hi hi⟩) fun p => by
      rw [IntermediateField.coe_div, hy, hy]; rfl).1.trans ?_⟩
  rw [ht, ht, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ((Finset.sum_le_sum (g := fun p => Height.logHeight₁ (y p.1) + Height.logHeight₁ (y p.2))
    fun p _ => ?_).trans_eq ?_) (Nat.cast_nonneg _)
  · rw [div_eq_mul_inv, ← Height.logHeight₁_inv (y p.2)]
    exact Height.logHeight₁_mul_le _ _
  · rw [Fintype.sum_prod_type]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    ring

theorem exists_arith_data_bound_after_action (h0 : GlobalSections2) (h1 : HeightAxioms) {M : ℕ} {𝒯} (hFamily26 : ThetaFamilyStructure g r M 𝒯) : ∃ a : ℕ, ∀ (T : CoordinateFamily (g + r)) (k : Special2.ComplexSubfield) [NumberField k]
    y (γ : SubFamily (g + r)) (X : ℕ), specializationData4 M T k y → FixesLowVectors γ → act2 γ.1 T ∈ siegelBlockMatrices g r → Module.finrank ℚ k + ht y ≤ X →
      0 ≤ ht y ∧ ∃ k', HasBoundedArithmeticData M (act2 γ.1 T) k' (a * X : ℕ) := by
  obtain ⟨e, e0, hMono24⟩ := hFamily26.mono
  refine ⟨e + 2 * Fintype.card (PreservesUpper g r M × PreservesUpper g r M), fun T k _ y γ X ⟨hT, hKCondition, hy⟩ hγ hT' hX => ?_⟩
  obtain ⟨π, ζ, hZetaPowOne, -, hMono24⟩ := hMono24 γ hγ
  obtain ⟨s, -, hMono24⟩ := hMono24 T hT
  replace hMono24 : ∀ i, ∃ j, co M (act2 γ.1 T) i = s * ζ j * co M T j := fun i =>
    ⟨(i.1, (π i.1).symm i.2), by rw [← hMono24, Equiv.apply_symm_apply]⟩
  choose ρ hMono24 using hMono24
  obtain ⟨c, hc⟩ := (hFamily26.off _ hT').2 none
  have n1 := mul_ne_zero_iff.1 (hMono24 _ ▸ hc)
  have ne : co M T ≠ 0 := Function.ne_iff.2 ⟨_, n1.2⟩
  have q : ∀ i j, co M (act2 γ.1 T) i / co M (act2 γ.1 T) j = ζ (ρ i) / ζ (ρ j) * coordinateRatio (co M T) (ρ i, ρ j) := fun i j => by
    rw [hMono24, hMono24, mul_assoc, mul_assoc, mul_div_mul_left _ _ (left_ne_zero_of_mul n1.1), mul_div_mul_comm, coordinateRatio]
  obtain ⟨k', _, le, hz, d⟩ := exists_field_with_root_of_unity k e0
  have : NeZero e := ⟨e0.ne'⟩
  have hZetaMem : ∀ j, ζ j ∈ k' := fun j => by
    obtain ⟨i, -, h⟩ := (isPrimitiveRoot_ex_inv e0).eq_pow_of_pow_eq_one (hZetaPowOne j)
    exact h ▸ pow_mem hz i
  have rk : firstRadius k (co M T) := fun i j => (show _ = co M T i / co M T j from hy (i, j)) ▸ (y (i, j)).2
  obtain ⟨hyPos, b⟩ := proj_height_products_le h0 ne hy
  have b2 := ((h1.1 _ _ (coordinateRatio (co M (act2 γ.1 T))) _ 0 (le_zero_of_root_unity_multiples fun p => ⟨_, e, _, e0.ne', by
    rw [div_pow, hZetaPowOne, hZetaPowOne, div_one], q p.1 p.2⟩)).2 (bounded_annihilating_of_ratios h0 rk ne) (Function.ne_iff.2 ⟨((none, c), (none, c)),
      div_ne_zero hc hc⟩)).2
  replace d : (Module.finrank ℚ k' : ℝ) ≤ e * Module.finrank ℚ k := by exact_mod_cast d
  refine ⟨hyPos, k', hT', inferInstance, le hKCondition, fun i j => q i j ▸ mul_mem (div_mem (hZetaMem _) (hZetaMem _)) (le (rk _ _)), ?_⟩
  push_cast at b2 ⊢
  have p1 := Nat.cast_nonneg (α := ℝ) e
  have p2 := Nat.cast_nonneg (α := ℝ) (Fintype.card (PreservesUpper g r M × PreservesUpper g r M))
  have hFinrankNonneg := Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ k)
  clear * - p1 p2 hFinrankNonneg b b2 d hyPos hX
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left hX p1, mul_le_mul_of_nonneg_left hX p2, mul_nonneg p1 hyPos,
    mul_nonneg p2 hyPos, mul_nonneg p1 hFinrankNonneg, mul_nonneg p2 hFinrankNonneg]

theorem symplectic_product_entry_bound {p q : MixedShimura2.IsPowerProductForm g r ℝ} {a b : ℝ} (hp : ∀ i j, |p i j| ≤ a) (hq : ∀ i j, |q i j| ≤ b) (i j : Fin r) :
    |(pᵀ * J (Fin g) ℝ * q) i j| ≤ Fintype.card (SymplecticIndex g) ^ 2 * (a * b) :=
  (abs_dotProduct_le_card_mul (f := (pᵀ * J (Fin g) ℝ) i) (fun l => abs_dotProduct_le_card_mul (f := pᵀ i) (g := fun m => J (Fin g) ℝ m l) (b := 1)
    (fun m => hp m i) fun m => by
      rcases l with l | l <;> rcases m with m | m <;> simp [J, one_apply] <;> split_ifs <;> simp)
    fun l => hq l j).trans_eq (by ring)

theorem shifted_block_re_bound {c : ℝ} {T : CoordinateFamily (g + r)} (h : IsReducedMixedPoint c T) {q p : ℕ} (q0 : 0 < q) {v : MixedShimura2.IsPowerProductForm g r ℤ} (hWitness : ∀ i j, |v i j| ≤ p)
    (i j : Fin r) : |(shiftedCentralBlock T (hqFixed q v) i j).re| ≤ (1 + Fintype.card (SymplecticIndex g) ^ 2 * p : ℕ) := by
  have b : ∀ i j, |realMatrix (hqFixed q v) i j| ≤ p := fun i j => by
    rw [show realMatrix (hqFixed q v) i j = (q : ℝ)⁻¹ * v i j by simp [realMatrix, hqFixed], abs_mul, abs_inv, Nat.abs_cast]
    exact (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ (by exact_mod_cast q0))).trans
      (by exact_mod_cast hWitness i j)
  have a1 := abs_le.1 (symplectic_product_entry_bound b h.2.2.1 i j)
  have a2 := abs_le.1 (symplectic_product_entry_bound h.2.2.1 b i j)
  have a3 := abs_le.1 (h.2.2.2 i j)
  rw [show (shiftedCentralBlock T (hqFixed q v) i j).re = (hSignSq T i j).re + 2⁻¹ * (((lowerUnit T)ᵀ * J (Fin g) ℝ * realMatrix (hqFixed q v)) i j -
    ((realMatrix (hqFixed q v))ᵀ * J (Fin g) ℝ * lowerUnit T) i j) from rfl, abs_le]
  push_cast
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]

theorem row_spans_of_small {U : Submodule ℚ (MatrixFamily g ℚ)} {X : ℝ} {Y : ℕ} (h : ThetaMatrixArithmetic.Small2 (U : Set (MatrixFamily g ℚ)) X) (le : X ≤ Y) : SpannedByBounded U Y :=
  fun _ hx => Submodule.span_mono (fun _ h => And.intro h.1 (h.2.imp fun _ h =>
    And.intro (fun i j => by exact_mod_cast (h.2 i j).trans le) h.1.symm)) (h hx)

theorem size_at_most_of_transformed (x : Ext) {γ : SubFamily (g + r)} (hγ : FixesLowVectors γ) {T : CoordinateFamily (g + r)} (hT : T ∈ siegelBlockMatrices g r) {N : ℕ}
    (h : SpannedByBounded (beta2 ⊥ (act2 γ.1 T)).toSubmodule N) : SizeAtMost2 (beta2 ⊥ T) N := by
  obtain ⟨f, -, -, ⟨-, rho_inv_mul_rho, -, -, hPullCompat, hRedInput, -⟩, -⟩ := x
  have hGammaProperties := ((rho_inv_mul_rho g r).2.2.1 γ hγ).1
  have u := SymplecticGroup.symplectic_det hGammaProperties.1
  have c := duplication_normalizer_inf hPullCompat hRedInput hGammaProperties ((hRedInput g r _ hGammaProperties).2.2.1 ⊥ T hT)
  rw [← (f.hL2 _).1] at c
  refine ((hRedInput g r _ (hRedInput g r _ hGammaProperties).1).2.2.2 (beta2 ⊥ (act2 γ.1 T)) _ fun A => ?_).1 γ⁻¹ (inv_eq_left_inv (by
    rw [← ThetaAndLieBounds.T.rat_matrix_mul, ← Submonoid.coe_mul, inv_mul_cancel]; exact ThetaAndLieBounds.T.rat_matrix_one)) N ⟨1, fun j => one_mulVec _,
      h.trans (Submodule.span_mono fun A h => And.intro h.1 (h.2.imp fun B h => And.intro h.1 ?_))⟩
  · refine Iff.trans ?_ (c _).symm
    simp only [nonsing_inv_nonsing_inv _ u, mul_assoc, mul_nonsing_inv_cancel_left _ _ u, mul_nonsing_inv _ u, mul_one]
    rfl
  · rw [inv_one, show intToRat (1 : SubFamily (g + r)).1 = 1 from ThetaAndLieBounds.T.rat_matrix_one, one_mul, mul_one]
    exact h.2

theorem mixed_bounds_from_normalizer : MixedBoundsFromNormalizerData := by
  intro x h0 h1 hE4_2 beta c2 hAuxInput hSecondInput hE5_2 hBound59 g
  have f := x.fr
  obtain ⟨m1, rho_inv_mul_rho, hMCondition, -, hPullCompat, hRedInput, -⟩ := x.zero_add_shift_eq_mixed_add_zero
  obtain ⟨c, c0, red⟩ := f.reduction_const g
  refine frobeniusData_mono (frobeniusData_and2 (frobeniusData_and2 (hBound59 g c c0) (beta g)) (x.b.2.2.2.1 g)) ?_
  rintro M - ⟨⟨hBound59, beta⟩, c', 𝒯, hLevelCondition⟩ r
  obtain ⟨a, pr⟩ := exists_arith_data_bound_after_action h0 h1 (x.b.2.2.2.2.1 g r M c' 𝒯 hLevelCondition)
  obtain ⟨e₁, hBound59⟩ := hBound59 r
  obtain ⟨e₂, c2⟩ := c2 g r
  obtain ⟨e₃, beta⟩ := beta r
  obtain ⟨e₄, hE4_2⟩ := hE4_2 (r * r)
  obtain ⟨e₅, hE5_2⟩ := hE5_2 g r
  obtain ⟨p, hp⟩ : ∃ p : ℕ → ℕ, p = fun x => (a * x + 2) ^ e₁ := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℕ → ℕ, Y = fun x => (p x + 2) ^ e₂ + p x := ⟨_, rfl⟩
  obtain ⟨Z, hZDef⟩ : ∃ Z : ℕ → ℕ, Z = fun x => a * x * (a * x * (Y x + 2) ^ e₃) ^ Fintype.card (Fin (r * r)) +
    (Y x + 2) ^ e₃ * (a * x + 1) := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : ℕ → ℕ, W = fun x => (Z x + 2) ^ e₄ + (Y x + 2) ^ e₃ + p x + (1 + Fintype.card (SymplecticIndex g) ^ 2 * p x) :=
    ⟨_, rfl⟩
  obtain ⟨e, he⟩ := IsPolynomiallyBounded.real_ceiling_bound (f := fun x => ((W x + 2) ^ e₂ + p x + 2) ^ e₅) (by subst hW hZDef hY hp; fun_prop)
  refine ⟨e, fun T k _ y hy => ?_⟩
  obtain ⟨γ, hγ, hr⟩ := (hMCondition g r).2.2.2.2.2.2 c red T hy.1
  obtain ⟨hyPos, k', hk⟩ := pr T k y γ _ hy hγ hr.1 (Nat.le_ceil _)
  refine ⟨_, size_at_most_of_transformed x hγ hy.1 ?_, he _ (by positivity)⟩
  clear he pr hyPos hLevelCondition red hγ
  generalize ⌈Module.finrank ℚ k + ht y⌉₊ = X at hk ⊢
  generalize act2 γ.1 T = T' at hr hk ⊢
  clear hy y T γ
  replace hp := congrFun hp X
  replace hY := congrFun hY X
  replace hZDef := congrFun hZDef X
  replace hW := congrFun hW X
  beta_reduce at hp hY hZDef hW
  generalize p X = p at *
  generalize Y X = Y at *
  generalize Z X = Z at *
  generalize W X = W at *
  generalize a * X = X at *
  obtain ⟨𝔩, q, v₀, U, hl, s1', s2, q0, hQBound, b2, hUCondition, mU⟩ := hBound59 T' k' X hr hk
  clear hBound59
  rw [← hp] at hQBound hUCondition
  replace b2 : ∀ i j, |v₀ i j| ≤ p := fun i j => (b2 i j).trans_eq (by exact_mod_cast hp.symm)
  have hXPowLeSum : ((X : ℝ) + 2) ^ e₁ ≤ ((W + 2) ^ e₂ + p : ℕ) := by exact_mod_cast hp.ge.trans (Nat.le_add_left p _)
  obtain ⟨χ, hχ, c2⟩ := c2 U p hUCondition
  obtain ⟨n, n0, hNBound, beta⟩ := beta T' k' X Y q v₀ U hk q0 (by omega) (row_spans_mono hUCondition (by omega))
    (branch_mul_mem_realSpan f.existsSubspace hr.2.1.1 mU.1) mU.2.1
  replace beta := fun l => beta (χ l) (hχ l).1 fun i j => ((hχ l).2 i j).trans (by
    exact_mod_cast (hY ▸ Nat.le_add_right _ p : (p + 2) ^ e₂ ≤ Y))
  have := hk.2.1
  have dX : Module.finrank ℚ k' ≤ X := Nat.cast_le.1 hk.2.2.2.2.1
  obtain ⟨K, _, -, hKBound, hK⟩ := exists_common_field_extension4 k' (b := X * (Y + 2) ^ e₃)
    (P := fun l K => ex (n * ((χ l).map Int.cast * shiftedCentralBlock T' (hqFixed q v₀)).trace) ∈ K) fun l => (beta l).imp fun K h =>
      ⟨h.1, h.2.2.1.trans (Nat.mul_le_mul_right _ dX), fun _ le => le h.2.2.2.1⟩
  have : NumberField K := {}
  have R := hE4_2 K Z _ (Nat.cast_le.2 (hKBound.trans ((Nat.mul_le_mul_right _ dX).trans (by omega)))) fun l => ⟨hK l,
    (beta l).elim fun _ h => h.2.2.2.2.trans ((mul_le_mul_of_nonneg_left (add_le_add_left hk.2.2.2.2.2 1)
      (by positivity)).trans (by exact_mod_cast (by omega : (Y + 2) ^ e₃ * (X + 1) ≤ Z)))⟩
  clear beta hE4_2 hK hKBound
  obtain ⟨q', s₀, L, hQCondition, d1, d2, d3, hLProperty⟩ := c2 (shiftedCentralBlock T' (hqFixed q v₀)) W n n0 (by omega) (((hMCondition g r).1 T' hr.1).2.1.add
    ((((m1 g r).1 ℝ 0 0 0 0 0 _ _ 0 0).2.2.2.1.smul _).map _)) (by omega)
    (fun i j => (shifted_block_re_bound hr q0 b2 i j).trans (Nat.cast_le.2 (by omega)))
    (R.mono (by exact_mod_cast (by omega : (Z + 2) ^ e₄ ≤ W)))
  clear c2 R
  have A2 := hSecondInput g r _ 𝔩 U L hl ⟨((f.existsSubspace g).2.2.2.2 _ hr.2.1.1).1.2.1, hLProperty.2.1, mU.1, hLProperty.2.2.1⟩
  obtain ⟨𝔢, hSubmoduleCarrierEq⟩ : ∃ 𝔢 : Submodule ℚ (MatrixFamily g ℚ), (𝔢 : Set (MatrixFamily g ℚ)) = IntLatticeEnd (-hcLe2 (tau2 T')) :=
    ⟨Subalgebra.toSubmodule (Subalgebra.centralizer ℚ (intStep (Siegel2.partner (tau2 T')))), Set.ext fun a => (mem_commutant_iff_commute f hr.2.1.1 a).symm⟩
  rw [← hSubmoduleCarrierEq] at A2 s2
  refine hE5_2 𝔩.toSubmodule 𝔢 U L _ q q' v₀ s₀ _ (row_spans_of_small s1' hXPowLeSum) (row_spans_of_small s2 hXPowLeSum) (row_spans_mono hUCondition (by omega))
    (row_spans_mono d3 (by omega)) q0 (by omega) hQCondition (by omega) (fun i j => (b2 i j).trans (by exact_mod_cast Nat.le_add_left _ _))
    (fun i j => (d2 i j).trans (by exact_mod_cast Nat.le_add_right _ _)) (Matrix.ext fun i j => ?_) fun A => ?_
  · simpa [hqFixed, hQCondition.ne'] using hLProperty.1.apply i j
  · rw [beta2, span_bot_eq_partner m1]
    exact (duplication_normalizer_inf hPullCompat hRedInput (lift_isLowFixingSymplectic rho_inv_mul_rho _ hLProperty.1) (hAuxInput g r T' hr.1 _ U _ L mU hLProperty) A).trans (A2 _)

end MixedShimura2.MixedArithmeticBounds
