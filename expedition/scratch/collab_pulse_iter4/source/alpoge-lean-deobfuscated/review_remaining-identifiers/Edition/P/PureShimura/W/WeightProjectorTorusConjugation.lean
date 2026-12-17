/- Reading edition
Develops entrywise valuation bounds, weight projector decompositions and torus conjugation
estimates over ℚ_l, then combines several bounded inputs with explicit exponent
bookkeeping to bound conjugated torus elements.
-/

import Mathlib
import P.PureShimura.P.PadicLieGroupUnipotentApproximationFramework
import P.PureShimura.L.LagrangeWeightProjectorBounds
import P.PureShimura.S.Sl2TripleExponentialTorusAction
import P.PureShimura.N.NilpotentExponentialUnipotents
import P.PureShimura.U.UnipotentWordsInWeightFiltrations
import P.PureShimura.S.SingleWeightProjectorsAndFinitenessBranch

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
noncomputable section
namespace PureShimura2.PadicLevelBounds
open Matrix

section SymmetricForms
variable {K : Type} [Field K] {v : Val K} {ι κ : Type}

theorem vecBound_mono {x : ι → K} {r s : ℝ} (h : logT v r x) (hs : r ≤ s) : logT v s x := fun i => (h i).trans hs
theorem matBound_mono2 {A : Matrix ι κ K} {r s : ℝ} (h : RationalPeriodMap v r A) (hs : r ≤ s) : RationalPeriodMap v s A :=
  fun i j => (h i j).trans hs
theorem vecBound_neg {x : ι → K} {r : ℝ} (h : logT v r x) : logT v r (-x) := fun i => by
  rw [Pi.neg_apply, AbsoluteValue.map_neg]; exact h i
theorem vecBound_sub2 {x y : ι → K} {r : ℝ} (hx : logT v r x) (hy : logT v r y) : logT v r (x - y) := by
  rw [sub_eq_add_neg]; exact hx.add (vecBound_neg hy)
theorem matBound_sub4 {A B : Matrix ι κ K} {r : ℝ} (ha : RationalPeriodMap v r A) (hb : RationalPeriodMap v r B) : RationalPeriodMap v r (A - B) :=
  fun i => vecBound_sub2 (ha i) (hb i)
theorem vecBound_smul {c : K} {x : ι → K} {ρ r : ℝ} (hc : v.ν c ≤ ρ) (h : logT v r x) (h0 : 0 ≤ r) :
    logT v (ρ * r) (c • x) := fun i => by
  rw [Pi.smul_apply, smul_eq_mul, map_mul]
  exact mul_le_mul hc (h i) (v.ν.nonneg _) ((v.ν.nonneg _).trans hc)
theorem matBound_smul {c : K} {A : Matrix ι κ K} {ρ r : ℝ} (hc : v.ν c ≤ ρ) (h : RationalPeriodMap v r A) (h0 : 0 ≤ r) :
    RationalPeriodMap v (ρ * r) (c • A) := fun i => vecBound_smul hc (h i) h0
theorem vecBound_sum {α : Type} (s : Finset α) {f : α → ι → K} {r : ℝ} (h0 : 0 ≤ r)
    (h : ∀ a ∈ s, logT v r (f a)) : logT v r (∑ a ∈ s, f a) := fun i => by
  rw [Finset.sum_apply]; exact nu_sum_le s h0 fun a ha => h a ha i
theorem matBound_sum {α : Type} (s : Finset α) {f : α → Matrix ι κ K} {r : ℝ} (h0 : 0 ≤ r)
    (h : ∀ a ∈ s, RationalPeriodMap v r (f a)) : RationalPeriodMap v r (∑ a ∈ s, f a) := fun i j => by
  rw [Matrix.sum_apply]; exact nu_sum_le s h0 fun a ha => h a ha i j
theorem vecBound_zero3 {r : ℝ} (h0 : 0 ≤ r) : logT v r (0 : ι → K) := fun i => by simpa using h0
end SymmetricForms

section PolynomialWitness
variable {n : ℕ} {K : Type} [Field K] {v : Val K}
theorem matBound_of_sub_one {A : SquareMatrix n K} {R : ℝ} (h : RationalPeriodMap v R (A - 1)) (hR : 1 ≤ R) : RationalPeriodMap v R A := by
  have := (matBound_mono2 (entryBound_one (v := v) (n := n)) hR).add h
  rwa [add_sub_cancel] at this
theorem sum_mulVec2 {α : Type} (s : Finset α) (M : α → SquareMatrix n K) (y : Vec2 n K) :
    (∑ a ∈ s, M a) *ᵥ y = ∑ a ∈ s, M a *ᵥ y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_mulVec, ih]
theorem inv_mulVec_eigen2 {T : GL (Fin n) K} {μ : K} (hμ : μ ≠ 0) {y : Vec2 n K} (h : T.1 *ᵥ y = μ • y) :
    (T⁻¹).1 *ᵥ y = μ⁻¹ • y := by
  have e := congrArg ((T⁻¹).1 *ᵥ ·) h
  simp only [mulVec_mulVec, Units.inv_mul, one_mulVec, mulVec_smul] at e
  calc (T⁻¹).1 *ᵥ y = μ⁻¹ • (μ • (T⁻¹).1 *ᵥ y) := by rw [smul_smul, inv_mul_cancel₀ hμ, one_smul]
    _ = μ⁻¹ • y := by rw [← e]
end PolynomialWitness

section HeightEstimates6
variable {n : ℕ} {L : LieLattice2 n} {K : Type} [Field K] [CharZero K] {x : Vec2 n K} {π : ℤ → SquareMatrix n K}

theorem sum_projectors_eq_one (hDataZ : residualTerm2 L 2 x) (hπ : ∀ j i (y : Vec2 n K), y ∈ wt L x i → π j *ᵥ y = if i = j then y else 0) :
    ∑ j ∈ Finset.Icc (-2 : ℤ) 2, π j = 1 := matrix_ext_on_weights hDataZ fun i hi y hy => by
  have hi' : i ∈ Finset.Icc (-2 : ℤ) 2 := by
    obtain ⟨h1, h2⟩ := hi; push_cast at h1 h2; exact Finset.mem_Icc.2 ⟨h1, h2⟩
  rw [sum_mulVec2, one_mulVec]
  simp only [hπ _ i y hy]
  rw [Finset.sum_ite_eq, if_pos hi']

theorem eq_sum_eigen_projectors (hDataZ : residualTerm2 L 2 x) (hπ : ∀ j i (y : Vec2 n K), y ∈ wt L x i → π j *ᵥ y = if i = j then y else 0)
    {T : SquareMatrix n K} {f : ℤ → K} (hT : ∀ i, ∀ y ∈ wt L x i, T *ᵥ y = f i • y) :
    T = ∑ j ∈ Finset.Icc (-2 : ℤ) 2, f j • π j := matrix_ext_on_weights hDataZ fun i hi y hy => by
  have hi' : i ∈ Finset.Icc (-2 : ℤ) 2 := by
    obtain ⟨h1, h2⟩ := hi; push_cast at h1 h2; exact Finset.mem_Icc.2 ⟨h1, h2⟩
  rw [hT i y hy, sum_mulVec2]
  simp only [Matrix.smul_mulVec, hπ _ i y hy, smul_ite, smul_zero]
  rw [Finset.sum_ite_eq, if_pos hi']

theorem projector_mulVec_mem_weight (hDataZ : residualTerm2 L 2 x) (hπ : ∀ j i (y : Vec2 n K), y ∈ wt L x i → π j *ᵥ y = if i = j then y else 0)
    (j : ℤ) (z : Vec2 n K) : π j *ᵥ z ∈ wt L x j := by
  have hk : ⊤ ≤ (wt L x j).comap (π j).mulVecLin := by
    unfold residualTerm2 at hDataZ
    rw [← hDataZ]
    refine iSup₂_le fun i _ y hy => ?_
    rw [Submodule.mem_comap, Matrix.mulVecLin_apply, hπ j i y hy]
    split_ifs with h
    · exact h ▸ hy
    · exact Submodule.zero_mem _
  exact hk Submodule.mem_top

theorem projector_kills_lower (hπ : ∀ j i (y : Vec2 n K), y ∈ wt L x i → π j *ᵥ y = if i = j then y else 0)
    {i j : ℤ} (hij : i < j) {z : Vec2 n K} (hz : z ∈ lo L x i) : π j *ᵥ z = 0 := by
  have hk : lo L x i ≤ LinearMap.ker (π j).mulVecLin := by
    refine iSup₂_le fun i' hi' y hy => ?_
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hπ j i' y hy, if_neg (by omega)]
  exact hk hz

theorem weight_le_lower {i j : ℤ} (h : j ≤ i) : wt L x j ≤ lo L x i := le_iSup₂_of_le j h le_rfl
end HeightEstimates6

section AuxiliaryBounds5
variable {l : ℕ} [Fact l.Prime]

theorem padicVal_eq_norm (q : ℚ_[l]) : (padicVal l).ν q = ‖q‖ := rfl

theorem one_le_prime_real2 : (1 : ℝ) ≤ l := by exact_mod_cast (Fact.out : l.Prime).one_lt.le

theorem padicVal_prime_zpow (k : ℤ) : (padicVal l).ν ((l : ℚ_[l]) ^ k) = (l : ℝ) ^ (-k) := by
  rw [padicVal_eq_norm, norm_zpow, Padic.norm_p, _root_.inv_zpow']

theorem padicVal_prime_zpow_le {k m : ℤ} (h : -k ≤ m) : (padicVal l).ν ((l : ℚ_[l]) ^ k) ≤ (l : ℝ) ^ m := by
  rw [padicVal_prime_zpow]; exact _root_.zpow_le_zpow_right₀ one_le_prime_real2 h
end AuxiliaryBounds5

section ParameterChoice
variable {n l : ℕ} [Fact l.Prime] {L : LieLattice2 n} {x : Vec2 n ℚ_[l]} {π : ℤ → SquareMatrix n ℚ_[l]}

theorem torus_eq_projector_sum (hDataZ : residualTerm2 L 2 x) (hπ : ∀ j i (y : Vec2 n ℚ_[l]), y ∈ wt L x i → π j *ᵥ y = if i = j then y else 0)
    {a : ℕ} {t : padicGL n l} (ht : ∀ i, ∀ y ∈ wt L x i, t.1 *ᵥ y = (l : ℚ_[l]) ^ ((a : ℤ) * i) • y) :
    t.1 = ∑ j ∈ Finset.Icc (-2 : ℤ) 2, (l : ℚ_[l]) ^ ((a : ℤ) * j) • π j ∧
    (t⁻¹).1 = ∑ j ∈ Finset.Icc (-2 : ℤ) 2, (l : ℚ_[l]) ^ (-((a : ℤ) * j)) • π j := by
  have hl : (l : ℚ_[l]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
  refine ⟨eq_sum_eigen_projectors hDataZ hπ ht, eq_sum_eigen_projectors hDataZ hπ fun i y hy => ?_⟩
  rw [inv_mulVec_eigen2 (_root_.zpow_ne_zero _ hl) (ht i y hy), ← _root_.zpow_neg]

theorem torus_matBound (hDataZ : residualTerm2 L 2 x) (hπ : ∀ j i (y : Vec2 n ℚ_[l]), y ∈ wt L x i → π j *ᵥ y = if i = j then y else 0)
    {B : ℝ} (hB : 0 ≤ B) (hPeriodMaps : ∀ j, RationalPeriodMap (padicVal l) B (π j))
    {a : ℕ} {t : padicGL n l} (ht : ∀ i, ∀ y ∈ wt L x i, t.1 *ᵥ y = (l : ℚ_[l]) ^ ((a : ℤ) * i) • y) :
    RationalPeriodMap (padicVal l) ((l : ℝ) ^ (2 * (a : ℤ)) * B) t.1 ∧ RationalPeriodMap (padicVal l) ((l : ℝ) ^ (2 * (a : ℤ)) * B) (t⁻¹).1 := by
  obtain ⟨e1, e2⟩ := torus_eq_projector_sum hDataZ hπ ht
  have h0 : 0 ≤ (l : ℝ) ^ (2 * (a : ℤ)) * B := mul_nonneg (_root_.zpow_nonneg (by positivity) _) hB
  refine ⟨?_, ?_⟩
  · rw [e1]
    refine matBound_sum _ h0 fun j hj => matBound_smul (padicVal_prime_zpow_le ?_) (hPeriodMaps j) hB
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hj
    nlinarith
  · rw [e2]
    refine matBound_sum _ h0 fun j hj => matBound_smul (padicVal_prime_zpow_le ?_) (hPeriodMaps j) hB
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hj
    nlinarith

theorem torus_conj_twoSided_bound (hDataZ : residualTerm2 L 2 x) (hπ : ∀ j i (y : Vec2 n ℚ_[l]), y ∈ wt L x i → π j *ᵥ y = if i = j then y else 0)
    {B : ℝ} (hB : 0 ≤ B) (hPeriodMaps : ∀ j, RationalPeriodMap (padicVal l) B (π j))
    {a : ℕ} {t k : padicGL n l} (ht : ∀ i, ∀ y ∈ wt L x i, t.1 *ᵥ y = (l : ℚ_[l]) ^ ((a : ℤ) * i) • y)
    (hk : RationalPeriodMap (padicVal l) 1 k.1) (hk' : RationalPeriodMap (padicVal l) 1 (k⁻¹).1) :
    Control (padicVal l) (((l : ℝ) ^ (2 * (a : ℤ)) * B) * 1 * ((l : ℝ) ^ (2 * (a : ℤ)) * B)) (t⁻¹ * k * t) := by
  obtain ⟨hBt, bt'⟩ := torus_matBound hDataZ hπ hB hPeriodMaps ht
  have h0 : 0 ≤ (l : ℝ) ^ (2 * (a : ℤ)) * B := mul_nonneg (_root_.zpow_nonneg (by positivity) _) hB
  refine ⟨?_, ?_⟩
  · rw [Units.val_mul, Units.val_mul]
    exact (bt'.mul hk h0 zero_le_one).mul hBt (by positivity) h0
  · have e : (t⁻¹ * k * t)⁻¹ = t⁻¹ * k⁻¹ * t := by group
    rw [e, Units.val_mul, Units.val_mul]
    exact (bt'.mul hk' h0 zero_le_one).mul hBt (by positivity) h0
end ParameterChoice

section Reduction8
variable {n : ℕ} {L : LieLattice2 n} {K : Type} [Field K] [CharZero K]

theorem mulVec_mem_weight_conj {g : SquareMatrix n K} (hg : PureShimura2.L.harm L g) {x y : Vec2 n K} {i : ℤ} (hy : y ∈ wt L x i) :
    g *ᵥ y ∈ wt L (g *ᵥ x) i := by
  rw [mem_wt_iff3] at hy ⊢
  have e := congrArg (· *ᵥ y) (hg x)
  simp only [← mulVec_mulVec, hy, mulVec_smul] at e
  exact e.symm

theorem mulVec_mem_lower_conj {g : SquareMatrix n K} (hg : PureShimura2.L.harm L g) {x y : Vec2 n K} {i : ℤ} (hy : y ∈ lo L x i) :
    g *ᵥ y ∈ lo L (g *ᵥ x) i := by
  have hk : lo L x i ≤ (lo L (g *ᵥ x) i).comap g.mulVecLin :=
    iSup₂_le fun j hj z hz => by
      rw [Submodule.mem_comap, Matrix.mulVecLin_apply]
      exact weight_le_lower (L := L) hj (mulVec_mem_weight_conj hg hz)
  exact hk hy

theorem weightsSpan_conj {g : GL (Fin n) K} (hg : PureShimura2.L.harm L g.1) {x : Vec2 n K} {c : ℕ} (hDataZ : residualTerm2 L c x) :
    residualTerm2 L c (g.1 *ᵥ x) := by
  unfold residualTerm2 at hDataZ ⊢
  have hk : (⨆ i ∈ Set.Icc (-c : ℤ) c, wt L x i) ≤
      (⨆ i ∈ Set.Icc (-c : ℤ) c, wt L (g.1 *ᵥ x) i).comap g.1.mulVecLin :=
    iSup₂_le fun j hj z hz => by
      rw [Submodule.mem_comap, Matrix.mulVecLin_apply]
      exact le_iSup₂_of_le (f := fun i (_ : i ∈ Set.Icc (-c : ℤ) c) => wt L (g.1 *ᵥ x) i) j hj le_rfl
        (mulVec_mem_weight_conj hg hz)
  rw [hDataZ] at hk
  refine eq_top_iff.2 fun z _ => ?_
  have := hk (Submodule.mem_top (x := (g⁻¹).1 *ᵥ z))
  rwa [Submodule.mem_comap, Matrix.mulVecLin_apply, mulVec_mulVec, Units.mul_inv, one_mulVec] at this

theorem finrank_le_of_maps_into {g : GL (Fin n) K} {P Q : Submodule K (Vec2 n K)} (h : ∀ y ∈ P, g.1 *ᵥ y ∈ Q) :
    Module.finrank K P ≤ Module.finrank K Q := by
  have inj : Function.Injective g.1.mulVecLin := fun y z e => by
    have := congrArg ((g⁻¹).1 *ᵥ ·) e
    simpa [Matrix.mulVecLin_apply, mulVec_mulVec] using this
  rw [LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ inj P)]
  exact Submodule.finrank_mono fun z hz => by
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hz
    exact h y hy
end Reduction8

section OptimalSubvarieties2
variable {n l : ℕ} [Fact l.Prime] {L : LieLattice2 n} {x : Vec2 n ℚ_[l]} {π : ℤ → SquareMatrix n ℚ_[l]}

theorem mulVec_sum2 {α : Type} (s : Finset α) (M : SquareMatrix n ℚ_[l]) (f : α → Vec2 n ℚ_[l]) :
    M *ᵥ (∑ a ∈ s, f a) = ∑ a ∈ s, M *ᵥ f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, mulVec_add, ih]

theorem projector_mul_torus (hDataZ : residualTerm2 L 2 x) (hπ : ∀ j i (y : Vec2 n ℚ_[l]), y ∈ wt L x i → π j *ᵥ y = if i = j then y else 0)
    {a : ℕ} {T : padicGL n l} (hT : ∀ i, ∀ y ∈ wt L x i, T.1 *ᵥ y = (l : ℚ_[l]) ^ ((a : ℤ) * i) • y) (j : ℤ) :
    π j * T.1 = (l : ℚ_[l]) ^ ((a : ℤ) * j) • π j := matrix_ext_on_weights hDataZ fun i _ y hy => by
  rw [← mulVec_mulVec, hT i y hy, mulVec_smul, Matrix.smul_mulVec, hπ j i y hy]
  split_ifs with h
  · rw [h]
  · simp

theorem controlledApprox_lower_conj (hDataZ : residualTerm2 L 2 x) (hπ : ∀ j i (y : Vec2 n ℚ_[l]), y ∈ wt L x i → π j *ᵥ y = if i = j then y else 0)
    {B : ℝ} (hB : 0 ≤ B) (hPeriodMaps : ∀ j, RationalPeriodMap (padicVal l) B (π j))
    {a : ℕ} {T κ conjElt : padicGL n l} (hT : ∀ i, ∀ y ∈ wt L x i, T.1 *ᵥ y = (l : ℚ_[l]) ^ ((a : ℤ) * i) • y)
    (hκ : RationalPeriodMap (padicVal l) 1 κ.1) {V : Submodule ℚ_[l] (Vec2 n ℚ_[l])}
    (hConjAction2 : ∀ z ∈ V, conjElt.1 *ᵥ z = T.1 *ᵥ κ.1 *ᵥ (T⁻¹).1 *ᵥ z)
    (hkk' : RationalPeriodMap (padicVal l) 1 (conjElt⁻¹).1) (hInvMapsTo : ∀ z ∈ V, (conjElt⁻¹).1 *ᵥ z ∈ V)
    (hlo : ∀ i, ∀ z ∈ lo L (conjElt.1 *ᵥ x) i, (conjElt⁻¹).1 *ᵥ z ∈ lo L x i)
    (hr1 : (l : ℝ) ^ (-(a : ℤ)) * (B * B) ≤ 1) (i : ℤ) :
    IsBoundedApproximation (padicVal l) ((l : ℝ) ^ (-(a : ℤ)) * (B * B)) (V ⊓ lo L (conjElt.1 *ᵥ x) i) (lo L x i) := by
  intro z hz σ hσ hLogTBound4
  obtain ⟨hzV, hzMemRight⟩ := Submodule.mem_inf.1 hz
  obtain ⟨z₀, hz₀⟩ : ∃ z₀, z₀ = (conjElt⁻¹).1 *ᵥ z := ⟨_, rfl⟩
  have hz0MemV : z₀ ∈ V := hz₀ ▸ hInvMapsTo z hzV
  have hzZeroLo : z₀ ∈ lo L x i := hz₀ ▸ hlo i z hzMemRight
  have hz0Prop : logT (padicVal l) σ z₀ := by
    have := hkk'.mul_vec_eq_of_cm_fixed_torsion hLogTBound4 zero_le_one hσ
    rw [one_mul] at this
    rw [hz₀]; exact this
  have hzEq : z = T.1 *ᵥ κ.1 *ᵥ (T⁻¹).1 *ᵥ z₀ := by
    rw [← hConjAction2 z₀ hz0MemV, hz₀, mulVec_mulVec, Units.mul_inv, one_mulVec]
  have hres : ∀ w : Vec2 n ℚ_[l], w = ∑ j ∈ Finset.Icc (-2 : ℤ) 2, π j *ᵥ w := fun w => by
    rw [← sum_mulVec2, sum_projectors_eq_one hDataZ hπ, one_mulVec]
  have hw : (T⁻¹).1 *ᵥ z₀ = ∑ j' ∈ (Finset.Icc (-2 : ℤ) 2).filter (· ≤ i),
      (l : ℚ_[l]) ^ (-((a : ℤ) * j')) • (π j' *ᵥ z₀) := by
    rw [(torus_eq_projector_sum hDataZ hπ hT).2, sum_mulVec2]
    simp only [Matrix.smul_mulVec]
    refine (Finset.sum_filter_of_ne fun j' _ hNe => ?_).symm
    by_contra h
    exact hNe (by rw [projector_kills_lower hπ (not_le.1 h) hzZeroLo, smul_zero])
  have hFilterTerm : ∀ j ∈ (Finset.Icc (-2 : ℤ) 2).filter (fun j => ¬ j ≤ i),
      logT (padicVal l) ((l : ℝ) ^ (-(a : ℤ)) * (B * B) * σ) (π j *ᵥ z) := fun j hj => by
    have hji : i < j := not_le.1 (Finset.mem_filter.1 hj).2
    rw [hzEq, mulVec_mulVec _ (π j) T.1, projector_mul_torus hDataZ hπ hT j, Matrix.smul_mulVec, hw, mulVec_sum2, mulVec_sum2,
      Finset.smul_sum]
    refine vecBound_sum _ (by positivity) fun j' hj' => ?_
    have hjLe : j' ≤ i := (Finset.mem_filter.1 hj').2
    rw [mulVec_smul, mulVec_smul, smul_smul, ← zpow_add₀ (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)]
    have hTermProp : logT (padicVal l) (B * (1 * (B * σ))) (π j *ᵥ κ.1 *ᵥ π j' *ᵥ z₀) :=
      (hPeriodMaps j).mul_vec_eq_of_cm_fixed_torsion (hκ.mul_vec_eq_of_cm_fixed_torsion ((hPeriodMaps j').mul_vec_eq_of_cm_fixed_torsion hz0Prop hB hσ) zero_le_one (by positivity)) hB (by positivity)
    refine vecBound_mono (vecBound_smul (padicVal_prime_zpow_le (m := -(a : ℤ)) ?_) hTermProp (by positivity)) (le_of_eq (by ring))
    nlinarith
  have hd : logT (padicVal l) ((l : ℝ) ^ (-(a : ℤ)) * (B * B) * σ)
      (z - ∑ j ∈ (Finset.Icc (-2 : ℤ) 2).filter (· ≤ i), π j *ᵥ z) := by
    have h2 := Finset.sum_filter_add_sum_filter_not (Finset.Icc (-2 : ℤ) 2) (· ≤ i) (fun j => π j *ᵥ z)
    rw [← hres z] at h2
    rw [sub_eq_iff_eq_add.2 (h2.symm.trans (add_comm _ _))]
    exact vecBound_sum _ (by positivity) hFilterTerm
  refine ⟨∑ j ∈ (Finset.Icc (-2 : ℤ) 2).filter (· ≤ i), π j *ᵥ z, ?_, ?_, hd⟩
  · exact Submodule.sum_mem _ fun j hj => weight_le_lower (Finset.mem_filter.1 hj).2 (projector_mulVec_mem_weight hDataZ hπ j z)
  · have := vecBound_sub2 hLogTBound4 (vecBound_mono hd (mul_le_of_le_one_left hσ hr1))
    simpa using this
end OptimalSubvarieties2

section Finiteness2
variable {n : ℕ} {L : LieLattice2 n} {K : Type} [Field K] [CharZero K]

theorem mem_weight_neg {x y : Vec2 n K} {i : ℤ} (hy : y ∈ wt L x i) : y ∈ wt L (-x) (-i) := by
  rw [mem_wt_iff3] at hy ⊢
  rw [PureShimura2.L.ad_neg, neg_mulVec, hy, Int.cast_neg, neg_smul]

theorem weightsSpan_neg {x : Vec2 n K} {c : ℕ} (hDataZ : residualTerm2 L c x) : residualTerm2 L c (-x) := by
  unfold residualTerm2 at hDataZ ⊢
  rw [eq_top_iff, ← hDataZ]
  refine iSup₂_le fun i hi y hy => ?_
  exact le_iSup₂_of_le (f := fun i (_ : i ∈ Set.Icc (-c : ℤ) c) => wt L (-x) i) (-i)
    ⟨by linarith [hi.2], by linarith [hi.1]⟩ le_rfl (mem_weight_neg hy)

theorem mem_range_idempotent_iff2 {e : SquareMatrix n K} (he : e * e = e) {z : Vec2 n K} : z ∈ LinearMap.range e.mulVecLin ↔ e *ᵥ z = z :=
  ⟨fun ⟨w, hw⟩ => by rw [← hw, Matrix.mulVecLin_apply, mulVec_mulVec, he], fun h => ⟨z, h⟩⟩

theorem unipotentWord_conj {v : Val K} {c : ℕ} {V : Submodule K (Vec2 n K)} {h : Vec2 n K} {r r' : ℝ}
    {u P : GL (Fin n) K}
    (hex : ∀ y g (k : GL (Fin n) K), ExponentVector L y g → PureShimura2.L.harm L k.1 → ExponentVector L (k.1 *ᵥ y) (k * g * k⁻¹))
    (hP : PureShimura2.L.harm L P.1) (hMapsTo13 : ∀ y ∈ V ⊓ lo L (-h) (-1), P.1 *ᵥ y ∈ V ⊓ lo L (-h) (-1))
    (hLogTPreserve : ∀ y ∈ V ⊓ lo L (-h) (-1), logT v r y → logT v r' (P.1 *ᵥ y)) (hu : UniformResiduesBelowDepth L v c V h r u) :
    UniformResiduesBelowDepth L v c V h r' (P * u * P⁻¹) := by
  obtain ⟨s, hl, rfl, hs⟩ := hu
  refine ⟨s.map (fun g => P * g * P⁻¹), by simpa using hl, ?_, ?_⟩
  · clear hs hl
    induction s with
    | nil => simp
    | cons g s ih => simp only [List.map_cons, List.prod_cons, ← ih]; group
  · intro g' hg'
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hg'
    obtain ⟨y, hy, hyr, hyg⟩ := hs g hg
    exact ⟨P.1 *ᵥ y, hMapsTo13 y hy, hLogTPreserve y hy hyr, hex y g P hyg hP⟩
end Finiteness2

section ArithmeticGeometry
variable {n l : ℕ} [Fact l.Prime] {L : LieLattice2 n} {x : Vec2 n ℚ_[l]} {π : ℤ → SquareMatrix n ℚ_[l]}

theorem torus_inv_vecBound_lower_zero (hDataZ : residualTerm2 L 2 x)
    (hπ : ∀ j i (y : Vec2 n ℚ_[l]), y ∈ wt L x i → π j *ᵥ y = if i = j then y else 0)
    {B : ℝ} (hB : 0 ≤ B) (hPeriodMaps : ∀ j, RationalPeriodMap (padicVal l) B (π j))
    {a : ℕ} {T : padicGL n l} (hT : ∀ i, ∀ y ∈ wt L x i, T.1 *ᵥ y = (l : ℚ_[l]) ^ ((a : ℤ) * i) • y)
    {z : Vec2 n ℚ_[l]} (hz : z ∈ lo L x 0) {σ : ℝ} (hσ : 0 ≤ σ) (hLogTBound4 : logT (padicVal l) σ z) :
    logT (padicVal l) (B * σ) ((T⁻¹).1 *ᵥ z) := by
  rw [(torus_eq_projector_sum hDataZ hπ hT).2, sum_mulVec2]
  refine vecBound_sum _ (mul_nonneg hB hσ) fun j _ => ?_
  rw [Matrix.smul_mulVec]
  by_cases hj0 : j ≤ 0
  · have := vecBound_smul (padicVal_prime_zpow_le (k := -((a : ℤ) * j)) (m := 0) (by nlinarith))
      ((hPeriodMaps j).mul_vec_eq_of_cm_fixed_torsion hLogTBound4 hB hσ) (mul_nonneg hB hσ)
    rwa [_root_.zpow_zero, one_mul] at this
  · rw [projector_kills_lower hπ (not_le.1 hj0) hz, smul_zero]; exact vecBound_zero3 (mul_nonneg hB hσ)
end ArithmeticGeometry


section Alpoge
variable {n : ℕ} {L : LieLattice2 n} {K : Type} [Field K]

theorem withinBounds_mono4 {v : Val K} {c : ℕ} {b b' : ℝ} (h : withinBounds L v c b) (hb : b ≤ b') : withinBounds L v c b' :=
  ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_right hb (v.ν.nonneg _))⟩

theorem matBound_pow_mul {v : Val K} {b : ℝ} (hb : 0 ≤ b) {p q : ℕ} {A B : SquareMatrix n K} (ha : RationalPeriodMap v (b ^ p) A)
    (hb' : RationalPeriodMap v (b ^ q) B) : RationalPeriodMap v (b ^ (p + q)) (A * B) := by
  rw [pow_add]; exact ha.mul hb' (pow_nonneg hb _) (pow_nonneg hb _)

theorem vecBound_pow_mulVec {v : Val K} {b : ℝ} (hb : 0 ≤ b) {p q : ℕ} {A : SquareMatrix n K} {y : Vec2 n K} (ha : RationalPeriodMap v (b ^ p) A)
    (hy : logT v (b ^ q) y) : logT v (b ^ (p + q)) (A *ᵥ y) := by
  rw [pow_add]; exact ha.mul_vec_eq_of_cm_fixed_torsion hy (pow_nonneg hb _) (pow_nonneg hb _)

theorem matBound_pow_mono {v : Val K} {b : ℝ} (hb : 1 ≤ b) {p q : ℕ} (h : p ≤ q) {A : SquareMatrix n K} (ha : RationalPeriodMap v (b ^ p) A) :
    RationalPeriodMap v (b ^ q) A := matBound_mono2 ha (pow_le_pow_right₀ hb h)

theorem pow_mul_pow_eq (b : ℝ) (e C : ℕ) : (b ^ e) ^ C * b ^ e = b ^ (e * C + e) := by rw [pow_add, pow_mul]

theorem idempotent_mulVec_fixed {e A : SquareMatrix n K} (h : e * A = A * e) {z : Vec2 n K} (hz : e *ᵥ z = z) :
    e *ᵥ (A *ᵥ z) = A *ᵥ z := by
  rw [mulVec_mulVec, h, ← mulVec_mulVec, hz]

theorem mulVec_mem_of_map_eq {A : SquareMatrix n K} {V : Submodule K (Vec2 n K)} (h : V.map A.mulVecLin = V) {y : Vec2 n K} (hy : y ∈ V) :
    A *ᵥ y ∈ V := by
  rw [← h]; exact Submodule.mem_map.2 ⟨y, hy, rfl⟩

variable [CharZero K]

theorem weightsSpan_mono {x : Vec2 n K} {c c' : ℕ} (hDataZ : residualTerm2 L c x) (h : c ≤ c') : residualTerm2 L c' x := by
  unfold residualTerm2 at hDataZ ⊢
  rw [eq_top_iff, ← hDataZ]
  exact biSup_mono fun i hi => ⟨by have := hi.1; omega, by have := hi.2; omega⟩

theorem mulVec_mem_weight_of_commute2 {x y : Vec2 n K} {i : ℤ} {M : SquareMatrix n K} (hM : ad L K x * M = M * ad L K x) (hy : y ∈ wt L x i) :
    M *ᵥ y ∈ wt L x i := by
  rw [mem_wt_iff3] at hy ⊢
  rw [mulVec_mulVec, hM, ← mulVec_mulVec, hy, mulVec_smul]

theorem range_idempotent_lieSub {e : SquareMatrix n K} (he : e * e = e) (hc : ∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a) :
    Lie.Sub L (LinearMap.range e.mulVecLin) := fun x hx y hy => by
  rw [mem_range_idempotent_iff2 he] at hx hy ⊢
  show e *ᵥ (ad L K x *ᵥ y) = ad L K x *ᵥ y
  rw [mulVec_mulVec, ← hc x hx, ← mulVec_mulVec, hy]

theorem range_idempotent_centerless {e : SquareMatrix n K} (he : e * e = e) (hc : ∀ a, e *ᵥ a = a → (ad L K a * e = 0 → a = 0)) :
    ∀ a ∈ LinearMap.range e.mulVecLin, (∀ y ∈ LinearMap.range e.mulVecLin, ad L K a *ᵥ y = 0) → a = 0 :=
  fun a ha h => hc a ((mem_range_idempotent_iff2 he).1 ha) (matrix_ext fun z => by
    rw [← mulVec_mulVec, zero_mulVec]; exact h _ ⟨z, rfl⟩)
end Alpoge

def wordExponent2 (levelExp thirdExp : ℕ) : ℕ := (levelExp + 1) * thirdExp + ((levelExp + 1) * thirdExp + (levelExp + 1))
def projectorExponent (baseExp levelExp thirdExp : ℕ) : ℕ := (baseExp + (levelExp + 1)) * thirdExp + (baseExp + (levelExp + 1))
def combinedExponent2 (baseExp levelExp thirdExp : ℕ) : ℕ := wordExponent2 levelExp thirdExp + (projectorExponent baseExp levelExp thirdExp + 1)
def scaledExponent (baseExp levelExp thirdExp : ℕ) : ℕ := combinedExponent2 baseExp levelExp thirdExp * thirdExp + combinedExponent2 baseExp levelExp thirdExp
def doubleScaledExponent (baseExp levelExp thirdExp : ℕ) : ℕ := scaledExponent baseExp levelExp thirdExp * thirdExp + scaledExponent baseExp levelExp thirdExp
def totalExponent2 (baseExp levelExp thirdExp : ℕ) : ℕ := doubleScaledExponent baseExp levelExp thirdExp + projectorExponent baseExp levelExp thirdExp + wordExponent2 levelExp thirdExp

theorem torus_conj_bound_of_inputs (fb : factorization3) (hProjAux5 : UnipotentWordTranslation) (hProjBound3 : NilpotentExpEstimates) : Sl2CaseConjugateBounded := by
  intro c
  obtain ⟨baseExp, hCSpec⟩ := good_reduction_bound_holds2 c
  obtain ⟨levelExp, hCF⟩ := fb c
  obtain ⟨thirdExp, hAuxBound⟩ := hProjAux5 c
  obtain ⟨errorConstant, hCE⟩ := hProjBound3 c
  refine ⟨0, fun C _ => ⟨4 * (levelExp + 2 * baseExp) + 2 * baseExp + totalExponent2 baseExp levelExp thirdExp, ?_⟩⟩
  intro n L l _inst a β B δ w t d hB k hk g hg kappa hκ
  obtain ⟨T, hTEq⟩ : ∃ T, d.t₀ = T := ⟨_, rfl⟩
  rw [d.tt.2.1 hB, hTEq] at hκ ⊢
  have hT : ∀ i, ∀ y ∈ wt L d.x i, T.1 *ᵥ y = (l : ℚ_[l]) ^ ((a : ℤ) * i) • y := by
    rw [← hTEq]; exact d.tt.2.2
  have hTMemG : T ∈ G L ℚ_[l] := by rw [← hTEq, ← d.tt.2.1 hB]; exact d.tt.1.1
  obtain ⟨b, hPowEqB⟩ : ∃ b : ℝ, (l : ℝ) ^ β = b := ⟨_, rfl⟩
  have hBCondition : withinBounds L (padicVal l) c b := by rw [← hPowEqB]; exact d.ok.1
  have hb1 : 1 ≤ b := one_le_of_within_bounds L (padicVal l) hBCondition
  have hBNonneg : 0 ≤ b := zero_le_one.trans hb1
  have hOneLtL : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  have ty := d.ty.1
  have he := ty.main_of_bounds.1
  obtain ⟨hex, -, -, -, -⟩ := ty.two hB
  obtain ⟨-, hZ2, -, -, -⟩ := ty.isBounded_iff2
  have hTwoLeC : 2 ≤ c := by have := hBCondition.1; omega
  have hZc : residualTerm2 L c d.x := weightsSpan_mono hZ2 hTwoLeC
  have hxb : logT (padicVal l) b d.x := by rw [← hPowEqB]; exact d.rowSchedule.1 d.x (by simp)
  have hPiExists : ∀ j : ℤ, ∃ π : SquareMatrix n ℚ_[l], RationalPeriodMap (padicVal l) (b ^ baseExp) π ∧
      ∀ i (y : Vec2 n ℚ_[l]), y ∈ wt L d.x i → π *ᵥ y = if i = j then y else 0 := fun j => by
    obtain ⟨π, -, hPiCondition, hπ⟩ := hCSpec n L ℚ_[l] (padicVal l) b hBCondition d.x hZc hxb {j}
    refine ⟨π, hPiCondition, fun i y hy => ?_⟩
    split_ifs with hij
    · exact (hπ i y hy).1 (by simp [hij])
    · exact (hπ i y hy).2 (by simpa using hij)
  choose π hPeriodMaps hπ using hPiExists
  have hB0 : 0 ≤ b ^ baseExp := pow_nonneg hBNonneg baseExp
  have hx0 : d.x ∈ wt L d.x 0 := by rw [mem_wt_iff3, PureShimura2.L.ad_mulVec_self]; simp
  have hTFixesX : T.1 *ᵥ d.x = d.x := by rw [hT 0 d.x hx0]; simp
  have hInvTFixesX : (T⁻¹).1 *ᵥ d.x = d.x := by
    conv_lhs => rw [← hTFixesX]
    rw [mulVec_mulVec, Units.inv_mul, one_mulVec]
  have hAdXCommutesE : ad L ℚ_[l] d.x * d.e = d.e * ad L ℚ_[l] d.x := (ty.main_of_bounds.2.2 d.x hex).1
  have hECommutesT : d.e * T.1 = T.1 * d.e := matrix_ext_on_weights hZ2 fun i _ y hy => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, hT i y hy, mulVec_smul, hT i _ (mulVec_mem_weight_of_commute2 hAdXCommutesE hy)]
  have hECommutesInvT : d.e * (T⁻¹).1 = (T⁻¹).1 * d.e := (Commute.units_inv_right hECommutesT).eq
  have hKMem : k ∈ congruenceSubgroup3 L (padicVal l) ((l : ℝ) ^ (C * β))⁻¹ := hk.1.1.1.1
  have hKMemG : k ∈ G L ℚ_[l] := (Subgroup.mem_inf.1 hKMem).1
  obtain ⟨⟨hKCondition, hKBound⟩, ⟨hInvKCondition, -⟩⟩ := (Submonoid.mem_units_iff _ _).1 (Subgroup.mem_inf.1 hKMem).2
  have hKMemCentralizer : (k : SquareMatrix n ℚ_[l]) ∈ Submonoid.centralizer {d.e, w.1} := hk.1.1.1.2.1
  have hECommutesK : d.e * k.1 = k.1 * d.e := Submonoid.mem_centralizer_iff.1 hKMemCentralizer _ (by simp)
  have hECommutesInvK : d.e * (k⁻¹).1 = (k⁻¹).1 * d.e := (Commute.units_inv_right hECommutesK).eq
  have hKHomogeneous : PureShimura2.L.harm L k.1 := hKMemG.1.1
  have hInvKHomogeneous : PureShimura2.L.harm L (k⁻¹).1 := hKMemG.1.2
  have hAbsInvPowLeOne : |((l : ℝ) ^ (C * β))⁻¹| ≤ 1 := by
    rw [abs_of_pos (by positivity)]; exact inv_le_one_of_one_le₀ (one_le_pow₀ one_le_prime_real2)
  have hgV : ∀ y, d.e *ᵥ y = y → g.1 *ᵥ y = y := fun y hy => by rw [← hy, mulVec_mulVec, kappa]
  have hConjAgreeOnFixed : ∀ z, d.e *ᵥ z = z → (T⁻¹ * g * k * T).1 *ᵥ z = (T⁻¹ * k * T).1 *ᵥ z := fun z hz => by
    simp only [Units.val_mul, ← mulVec_mulVec]
    rw [hgV _ (idempotent_mulVec_fixed hECommutesK (idempotent_mulVec_fixed hECommutesT hz))]
  have hκ' : T⁻¹ * g * k * T ∈ congruenceSubgroup3 L (padicVal l) ‖(3 : ℚ_[l])‖ := hκ
  obtain ⟨⟨hKValMem, -⟩, ⟨hKInvValMem, -⟩⟩ := (Submonoid.mem_units_iff _ _).1 (Subgroup.mem_inf.1 hκ').2
  obtain ⟨V, hVRange⟩ : ∃ V, LinearMap.range d.e.mulVecLin = V := ⟨_, rfl⟩
  have hMemVIff : ∀ z, z ∈ V ↔ d.e *ᵥ z = z := fun z => by rw [← hVRange]; exact mem_range_idempotent_iff2 he
  have hVs : Lie.Sub L V := by rw [← hVRange]; exact range_idempotent_lieSub he fun a ha => (ty.main_of_bounds.2.2 a ha).1
  have hVc : ∀ a ∈ V, (∀ y ∈ V, ad L ℚ_[l] a *ᵥ y = 0) → a = 0 := by
    rw [← hVRange]; exact range_idempotent_centerless he fun a ha => (ty.main_of_bounds.2.2 a ha).2
  have hxV : d.x ∈ V := (hMemVIff _).2 hex
  by_cases hALe12 : a ≤ (levelExp + 2 * baseExp) * β
  · have hs := torus_conj_twoSided_bound hZ2 hπ hB0 hPeriodMaps hT hKCondition hInvKCondition
    have hz : (l : ℝ) ^ (2 * (a : ℤ)) = (l : ℝ) ^ (2 * a) := by
      rw [← _root_.zpow_natCast]; norm_cast
    have hle : (l : ℝ) ^ (2 * (a : ℤ)) * b ^ baseExp * 1 * ((l : ℝ) ^ (2 * (a : ℤ)) * b ^ baseExp) ≤
        (l : ℝ) ^ ((4 * (levelExp + 2 * baseExp) + 2 * baseExp + totalExponent2 baseExp levelExp thirdExp) * β) := by
      rw [hz, ← hPowEqB, ← pow_mul, mul_one, ← pow_add, ← pow_add]
      exact pow_le_pow_right₀ one_le_prime_real2 (by nlinarith [hALe12, Nat.zero_le (totalExponent2 baseExp levelExp thirdExp * β)])
    exact ⟨matBound_mono2 hs.1 hle, matBound_mono2 hs.2 hle⟩
  have hlg : (levelExp + 2 * baseExp) * β < a := not_le.1 hALe12
  obtain ⟨r, hrd⟩ : ∃ r : ℝ, r = (l : ℝ) ^ (-(a : ℤ)) * (b ^ baseExp * b ^ baseExp) := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by rw [hrd]; exact mul_nonneg (_root_.zpow_nonneg (by positivity) _) (mul_nonneg hB0 hB0)
  have hPowProdEq : b ^ levelExp * (b ^ baseExp * b ^ baseExp) = (l : ℝ) ^ ((levelExp + 2 * baseExp) * β) := by
    rw [← hPowEqB, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
  have hρ : b ^ levelExp * r < 1 := by
    have e1 : b ^ levelExp * r = (l : ℝ) ^ ((levelExp + 2 * baseExp) * β) / (l : ℝ) ^ a := by
      rw [hrd, ← hPowProdEq, _root_.zpow_neg, _root_.zpow_natCast, div_eq_mul_inv]; ring
    rw [e1, div_lt_one (by positivity)]
    exact pow_lt_pow_right₀ hOneLtL hlg
  have hr1 : r ≤ 1 := le_trans (le_mul_of_one_le_left hr0 (one_le_pow₀ hb1)) hρ.le
  have hKxMemV : k.1 *ᵥ d.x ∈ V := (hMemVIff _).2 (idempotent_mulVec_fixed hECommutesK hex)
  have hKxLattice : residualTerm2 L c (k.1 *ᵥ d.x) := weightsSpan_conj hKHomogeneous hZc
  have hDiffLogBound : logT (padicVal l) b (k.1 *ᵥ d.x - d.x) := by
    have h1 := hKBound.mul_vec_eq_of_cm_fixed_torsion hxb (abs_nonneg _) hBNonneg
    rw [sub_mulVec, one_mulVec] at h1
    exact vecBound_mono h1 (mul_le_of_le_one_left hBNonneg hAbsInvPowLeOne)
  have hConjAction2 : ∀ z ∈ V, k.1 *ᵥ z = T.1 *ᵥ (T⁻¹ * g * k * T).1 *ᵥ (T⁻¹).1 *ᵥ z := fun z hz => by
    rw [hConjAgreeOnFixed _ (idempotent_mulVec_fixed hECommutesInvT ((hMemVIff z).1 hz))]
    have e1 : k = T * (T⁻¹ * k * T) * T⁻¹ := by group
    conv_lhs => rw [e1]
    simp only [Units.val_mul, mulVec_mulVec, mul_assoc]
  have hInvMapsTo : ∀ z ∈ V, (k⁻¹).1 *ᵥ z ∈ V := fun z hz => (hMemVIff _).2 (idempotent_mulVec_fixed hECommutesInvK ((hMemVIff z).1 hz))
  have hKInvKx : (k⁻¹).1 *ᵥ (k.1 *ᵥ d.x) = d.x := by rw [mulVec_mulVec, Units.inv_mul, one_mulVec]
  have hlo : ∀ i, ∀ z ∈ lo L (k.1 *ᵥ d.x) i, (k⁻¹).1 *ᵥ z ∈ lo L d.x i := fun i z hz => by
    have := mulVec_mem_lower_conj hInvKHomogeneous hz; rwa [hKInvKx] at this
  have hGradedLevelData : ∀ i, IsBoundedApproximation (padicVal l) r (V ⊓ lo L (k.1 *ᵥ d.x) i) (lo L d.x i) ∧
      Module.finrank ℚ_[l] ↥(V ⊓ lo L d.x i) ≤ Module.finrank ℚ_[l] ↥(V ⊓ lo L (k.1 *ᵥ d.x) i) := fun i => by
    refine ⟨?_, finrank_le_of_maps_into (g := k) fun y hy => Submodule.mem_inf.2
      ⟨(hMemVIff _).2 (idempotent_mulVec_fixed hECommutesK ((hMemVIff y).1 (Submodule.mem_inf.1 hy).1)), mulVec_mem_lower_conj hKHomogeneous (Submodule.mem_inf.1 hy).2⟩⟩
    have hn := controlledApprox_lower_conj hZ2 hπ hB0 hPeriodMaps hT hKValMem hConjAction2 hInvKCondition hInvMapsTo hlo (by rw [← hrd]; exact hr1) i
    rwa [← hrd] at hn
  obtain ⟨u, u', hu, hu', hkx⟩ := (hCF n L ℚ_[l] (padicVal l) b hBCondition V d.x (k.1 *ᵥ d.x) r b hZc hxb hVs hxV hr0
    (hr1.trans hb1) le_rfl).1 hVc hKxLattice hKxMemV hDiffLogBound hρ hGradedLevelData
  have hBLePowSucc : b ≤ b ^ (levelExp + 1) := le_self_pow₀ hb1 (by omega)
  have hPowMulNonneg : 0 ≤ b ^ levelExp * r := mul_nonneg (pow_nonneg hBNonneg _) hr0
  have hPowMulLe : b ^ levelExp * r ≤ b ^ (levelExp + 1) := hρ.le.trans (one_le_pow₀ hb1)
  have hNegXLattice : residualTerm2 L c (-d.x) := weightsSpan_neg hZc
  have hNegXLogBound : logT (padicVal l) b (-d.x) := vecBound_neg hxb
  have hNegXMemV : -d.x ∈ V := V.neg_mem hxV
  have hStepLe := (hAuxBound n L ℚ_[l] (padicVal l) (b ^ (levelExp + 1)) (withinBounds_mono4 hBCondition hBLePowSucc) V d.x (b ^ levelExp * r) hZc
    (vecBound_mono hxb hBLePowSucc) hVs hxV hPowMulNonneg hPowMulLe).2
  obtain ⟨huSpec, hUpperBound, huInvMem, huV, huAction, -⟩ := hStepLe u hu
  obtain ⟨-, huInvBound, -, -, -, -⟩ := hStepLe u⁻¹ huInvMem
  rw [← pow_succ] at hu'
  have hSubspaceBound := (hAuxBound n L ℚ_[l] (padicVal l) (b ^ (levelExp + 1)) (withinBounds_mono4 hBCondition hBLePowSucc) V (-d.x) (b ^ (levelExp + 1)) hNegXLattice
    (vecBound_mono hNegXLogBound hBLePowSucc) hVs hNegXMemV (pow_nonneg hBNonneg _) le_rfl).2
  obtain ⟨huPrimeSpec, huPrimeBound, huPrimeInvMem, huPrimeFixesV, -, -⟩ := hSubspaceBound u' hu'
  obtain ⟨-, huPrimeInvBound, -, -, -, -⟩ := hSubspaceBound u'⁻¹ huPrimeInvMem
  have hu1 : RationalPeriodMap (padicVal l) (b ^ ((levelExp + 1) * thirdExp)) u.1 := matBound_of_sub_one (matBound_mono2 hUpperBound (by
    rw [pow_mul]; exact mul_le_of_le_one_right (pow_nonneg (pow_nonneg hBNonneg _) _) hρ.le)) (one_le_pow₀ hb1)
  have huInvPeriod : RationalPeriodMap (padicVal l) (b ^ ((levelExp + 1) * thirdExp)) (u⁻¹).1 := matBound_of_sub_one (matBound_mono2 huInvBound (by
    rw [pow_mul]; exact mul_le_of_le_one_right (pow_nonneg (pow_nonneg hBNonneg _) _) hρ.le)) (one_le_pow₀ hb1)
  have huPrimePeriod : RationalPeriodMap (padicVal l) (b ^ ((levelExp + 1) * thirdExp + (levelExp + 1))) u'.1 :=
    matBound_of_sub_one (by rw [← pow_mul_pow_eq b (levelExp + 1) thirdExp]; exact huPrimeBound) (one_le_pow₀ hb1)
  have huPrimeInvPeriod : RationalPeriodMap (padicVal l) (b ^ ((levelExp + 1) * thirdExp + (levelExp + 1))) (u'⁻¹).1 :=
    matBound_of_sub_one (by rw [← pow_mul_pow_eq b (levelExp + 1) thirdExp]; exact huPrimeInvBound) (one_le_pow₀ hb1)
  have hKPeriod : RationalPeriodMap (padicVal l) (b ^ 0) k.1 := by rw [pow_zero]; exact hKCondition
  have hKInvPeriod : RationalPeriodMap (padicVal l) (b ^ 0) (k⁻¹).1 := by rw [pow_zero]; exact hInvKCondition
  obtain ⟨m, hMDef⟩ : ∃ m, m = (u * u')⁻¹ * k := ⟨_, rfl⟩
  have hUnitsInG := (hCE n L ℚ_[l] (padicVal l) b hBCondition).1
  have hMMemG : m ∈ G L ℚ_[l] := by rw [hMDef]; exact mul_mem (inv_mem (mul_mem (hUnitsInG huSpec) (hUnitsInG huPrimeSpec))) hKMemG
  have hMHomogeneous : PureShimura2.L.harm L m.1 := hMMemG.1.1
  have hMFixesX : m.1 *ᵥ d.x = d.x := by
    rw [hMDef, Units.val_mul, ← mulVec_mulVec, hkx, mulVec_mulVec, Units.inv_mul, one_mulVec]
  have hTm : T * m = m * T := Units.ext (matrix_ext_on_weights hZ2 fun i _ y hy => by
    have hMyMemWt : m.1 *ᵥ y ∈ wt L d.x i := by have := mulVec_mem_weight_conj hMHomogeneous hy; rwa [hMFixesX] at this
    rw [Units.val_mul, Units.val_mul, ← mulVec_mulVec, ← mulVec_mulVec, hT i y hy, hT i _ hMyMemWt, mulVec_smul])
  have hk' : k = u * u' * m := by rw [hMDef, mul_inv_cancel_left]
  have heq : T⁻¹ * k * T = (T⁻¹ * u * T) * (T⁻¹ * u' * T) * m := by
    calc T⁻¹ * k * T = T⁻¹ * u * u' * (m * T) := by rw [hk']; group
      _ = T⁻¹ * u * u' * (T * m) := by rw [hTm]
      _ = (T⁻¹ * u * T) * (T⁻¹ * u' * T) * m := by group
  have hmid : m⁻¹ = k⁻¹ * (u * u') := by rw [hMDef]; group
  have hm1 : RationalPeriodMap (padicVal l) (b ^ wordExponent2 levelExp thirdExp) m.1 := by
    rw [hMDef, _root_.mul_inv_rev, Units.val_mul, Units.val_mul]
    exact matBound_pow_mono hb1 (le_of_eq (by unfold wordExponent2; ring))
      (matBound_pow_mul hBNonneg (matBound_pow_mul hBNonneg huPrimeInvPeriod huInvPeriod) hKPeriod)
  have hMInvPeriod : RationalPeriodMap (padicVal l) (b ^ wordExponent2 levelExp thirdExp) (m⁻¹).1 := by
    rw [hmid, Units.val_mul, Units.val_mul]
    exact matBound_pow_mono hb1 (le_of_eq (by unfold wordExponent2; ring))
      (matBound_pow_mul hBNonneg hKInvPeriod (matBound_pow_mul hBNonneg hu1 huPrimePeriod))
  have hMInvMapsV : ∀ y ∈ V, (m⁻¹).1 *ᵥ y ∈ V := fun y hy => by
    rw [hmid, Units.val_mul, Units.val_mul, ← mulVec_mulVec, ← mulVec_mulVec]
    exact hInvMapsTo _ (mulVec_mem_of_map_eq huV (mulVec_mem_of_map_eq huPrimeFixesV hy))
  have hTInvChart := (hCE n L ℚ_[l] (padicVal l) b hBCondition).2.1
  have hTInvHomogeneous : PureShimura2.L.harm L (T⁻¹).1 := hTMemG.1.2
  have hTInvPreservesLo : ∀ (h : Vec2 n ℚ_[l]) (i : ℤ), (T⁻¹).1 *ᵥ h = h → ∀ y ∈ V ⊓ lo L h i, (T⁻¹).1 *ᵥ y ∈ V ⊓ lo L h i :=
    fun h i hh y hy => Submodule.mem_inf.2 ⟨(hMemVIff _).2 (idempotent_mulVec_fixed hECommutesInvT ((hMemVIff y).1 (Submodule.mem_inf.1 hy).1)),
      by have := mulVec_mem_lower_conj hTInvHomogeneous (Submodule.mem_inf.1 hy).2; rwa [hh] at this⟩
  have hTInvFixNegX : (T⁻¹).1 *ᵥ (-d.x) = -d.x := by rw [mulVec_neg, hInvTFixesX]
  have hU' : UniformResiduesBelowDepth L (padicVal l) c V (-d.x) (b ^ (baseExp + (levelExp + 1))) (T⁻¹ * u' * T) := by
    have := unipotentWord_conj (P := T⁻¹) (r' := b ^ (baseExp + (levelExp + 1))) hTInvChart hTInvHomogeneous (by rw [neg_neg]; exact hTInvPreservesLo d.x (-1) hInvTFixesX)
      (fun y hy hyr => by
        rw [neg_neg] at hy
        rw [pow_add]
        exact torus_inv_vecBound_lower_zero hZ2 hπ hB0 hPeriodMaps hT
          (lo_mono L d.x (by norm_num) (Submodule.mem_inf.1 hy).2) (pow_nonneg hBNonneg _) hyr) hu'
    rwa [_root_.inv_inv] at this
  have hConjEstimate := torus_matBound hZ2 hπ hB0 hPeriodMaps hT
  have hU : UniformResiduesBelowDepth L (padicVal l) c V d.x ((l : ℝ) ^ (2 * (a : ℤ)) * b ^ baseExp * (b ^ levelExp * r)) (T⁻¹ * u * T) := by
    have := unipotentWord_conj (P := T⁻¹) (r' := (l : ℝ) ^ (2 * (a : ℤ)) * b ^ baseExp * (b ^ levelExp * r)) hTInvChart hTInvHomogeneous (hTInvPreservesLo (-d.x) (-1) hTInvFixNegX)
      (fun y _ hyr => hConjEstimate.2.mul_vec_eq_of_cm_fixed_torsion hyr (mul_nonneg (_root_.zpow_nonneg (by positivity) _) hB0) hPowMulNonneg) hu
    rwa [_root_.inv_inv] at this
  have hb2 : b ≤ b ^ (baseExp + (levelExp + 1)) := le_self_pow₀ hb1 (by omega)
  have hNegStepLe := (hAuxBound n L ℚ_[l] (padicVal l) (b ^ (baseExp + (levelExp + 1))) (withinBounds_mono4 hBCondition hb2) V (-d.x) (b ^ (baseExp + (levelExp + 1))) hNegXLattice
    (vecBound_mono hNegXLogBound hb2) hVs hNegXMemV (pow_nonneg hBNonneg _) le_rfl).2
  obtain ⟨-, hConjUBound, hUPrimeInvMem, -, -, -⟩ := hNegStepLe _ hU'
  obtain ⟨-, hUPrimeInvBound, -, hUPrimeInvPreservesV, -, -⟩ := hNegStepLe _ hUPrimeInvMem
  have hV1 : RationalPeriodMap (padicVal l) (b ^ projectorExponent baseExp levelExp thirdExp) (T⁻¹ * u' * T).1 :=
    matBound_of_sub_one (by rw [projectorExponent, ← pow_mul_pow_eq]; exact hConjUBound) (one_le_pow₀ hb1)
  have hV1' : RationalPeriodMap (padicVal l) (b ^ projectorExponent baseExp levelExp thirdExp) (T⁻¹ * u' * T)⁻¹.1 :=
    matBound_of_sub_one (by rw [projectorExponent, ← pow_mul_pow_eq]; exact hUPrimeInvBound) (one_le_pow₀ hb1)
  obtain ⟨pulledVec, hPulledVecDef⟩ : ∃ pulledVec, pulledVec = (m⁻¹).1 *ᵥ ((T⁻¹ * u' * T)⁻¹.1 *ᵥ d.x) := ⟨_, rfl⟩
  have hwb : logT (padicVal l) (b ^ combinedExponent2 baseExp levelExp thirdExp) pulledVec := by
    rw [hPulledVecDef]; exact vecBound_pow_mulVec hBNonneg hMInvPeriod (vecBound_pow_mulVec hBNonneg hV1' (by rw [pow_one]; exact hxb))
  have hwV : d.e *ᵥ pulledVec = pulledVec := (hMemVIff _).1 (by rw [hPulledVecDef]; exact hMInvMapsV _ (mulVec_mem_of_map_eq hUPrimeInvPreservesV hxV))
  have hConjFactor : T⁻¹ * u * T = (T⁻¹ * k * T) * m⁻¹ * (T⁻¹ * u' * T)⁻¹ := by rw [heq]; group
  have hUx : (T⁻¹ * u * T).1 *ᵥ d.x = (T⁻¹ * g * k * T).1 *ᵥ pulledVec := by
    rw [hConjAgreeOnFixed pulledVec hwV, hPulledVecDef]
    conv_lhs => rw [hConjFactor]
    simp only [Units.val_mul, mulVec_mulVec, mul_assoc]
  have hBLePowAux : b ≤ b ^ combinedExponent2 baseExp levelExp thirdExp := le_self_pow₀ hb1 (by unfold combinedExponent2; positivity)
  have hConjUxLog : logT (padicVal l) (b ^ combinedExponent2 baseExp levelExp thirdExp) ((T⁻¹ * u * T).1 *ᵥ d.x) := by
    rw [hUx]; have := hKValMem.mul_vec_eq_of_cm_fixed_torsion hwb zero_le_one (pow_nonneg hBNonneg _); rwa [one_mul] at this
  have hConjUxSubLog : logT (padicVal l) (b ^ combinedExponent2 baseExp levelExp thirdExp) ((T⁻¹ * u * T).1 *ᵥ d.x - d.x) :=
    vecBound_sub2 hConjUxLog (vecBound_mono hxb hBLePowAux)
  have hXMemLoNeg : d.x ∈ lo L (-d.x) 0 := weight_le_lower le_rfl (by simpa using mem_weight_neg hx0)
  have hConjDiffEq : (T⁻¹ * u * T).1 *ᵥ d.x - d.x = (T⁻¹).1 *ᵥ (u.1 *ᵥ d.x - d.x) := by
    rw [mulVec_sub, hInvTFixesX]; simp only [Units.val_mul, ← mulVec_mulVec, hTFixesX]
  have hConjDiffMem : (T⁻¹ * u * T).1 *ᵥ d.x - d.x ∈ V ⊓ lo L (-d.x) (-1) := by
    rw [hConjDiffEq]
    refine hTInvPreservesLo (-d.x) (-1) hTInvFixNegX _ (Submodule.mem_inf.2 ⟨V.sub_mem (mulVec_mem_of_map_eq huV hxV) hxV, ?_⟩)
    have := huAction 0 d.x hXMemLoNeg; rwa [zero_sub] at this
  have hTildeStep := hAuxBound n L ℚ_[l] (padicVal l) (b ^ combinedExponent2 baseExp levelExp thirdExp) (withinBounds_mono4 hBCondition hBLePowAux) V d.x (b ^ combinedExponent2 baseExp levelExp thirdExp) hZc
    (vecBound_mono hxb hBLePowAux) hVs hxV (pow_nonneg hBNonneg _) le_rfl
  obtain ⟨ũ, huTilde, hUTildeAct⟩ := hTildeStep.1 _ hConjDiffMem hConjUxSubLog
  rw [pow_mul_pow_eq] at huTilde
  have hBLePowTilde : b ≤ b ^ scaledExponent baseExp levelExp thirdExp :=
    hBLePowAux.trans (pow_le_pow_right₀ hb1 (by unfold scaledExponent; exact Nat.le_add_left _ _))
  have hUAux := (hAuxBound n L ℚ_[l] (padicVal l) (b ^ scaledExponent baseExp levelExp thirdExp) (withinBounds_mono4 hBCondition hBLePowTilde) V d.x (b ^ scaledExponent baseExp levelExp thirdExp) hZc
    (vecBound_mono hxb hBLePowTilde) hVs hxV (pow_nonneg hBNonneg _) le_rfl).2
  obtain ⟨-, hUTildeBound, huTildeInvMem, -, -, huTildeUnique⟩ := hUAux ũ huTilde
  obtain ⟨-, huTildeInvBound, -, -, -, -⟩ := hUAux ũ⁻¹ huTildeInvMem
  have hUTildeEq : ũ = T⁻¹ * u * T := huTildeUnique _ _ hU (by rw [hUTildeAct, add_sub_cancel])
  have hConjUPeriod : RationalPeriodMap (padicVal l) (b ^ doubleScaledExponent baseExp levelExp thirdExp) (T⁻¹ * u * T).1 :=
    matBound_of_sub_one (by rw [← hUTildeEq, doubleScaledExponent, ← pow_mul_pow_eq]; exact hUTildeBound) (one_le_pow₀ hb1)
  have hUU' : RationalPeriodMap (padicVal l) (b ^ doubleScaledExponent baseExp levelExp thirdExp) (T⁻¹ * u * T)⁻¹.1 :=
    matBound_of_sub_one (by rw [← hUTildeEq, doubleScaledExponent, ← pow_mul_pow_eq]; exact huTildeInvBound) (one_le_pow₀ hb1)
  have hfin : b ^ totalExponent2 baseExp levelExp thirdExp ≤ (l : ℝ) ^ ((4 * (levelExp + 2 * baseExp) + 2 * baseExp + totalExponent2 baseExp levelExp thirdExp) * β) := by
    rw [← hPowEqB, ← pow_mul]
    exact pow_le_pow_right₀ one_le_prime_real2 (by nlinarith [Nat.zero_le ((4 * (levelExp + 2 * baseExp) + 2 * baseExp) * β)])
  rw [heq]
  refine ⟨matBound_mono2 ?_ hfin, matBound_mono2 ?_ hfin⟩
  · rw [Units.val_mul, Units.val_mul]
    exact matBound_pow_mul hBNonneg (matBound_pow_mul hBNonneg hConjUPeriod hV1) hm1
  · have hinv : ((T⁻¹ * u * T) * (T⁻¹ * u' * T) * m)⁻¹ = m⁻¹ * (T⁻¹ * u' * T)⁻¹ * (T⁻¹ * u * T)⁻¹ := by group
    rw [hinv, Units.val_mul, Units.val_mul]
    exact matBound_pow_mono hb1 (le_of_eq (by unfold totalExponent2; ring)) (matBound_pow_mul hBNonneg (matBound_pow_mul hBNonneg hMInvPeriod hV1') hUU')

theorem torus_conj_bound : Sl2CaseConjugateBounded := torus_conj_bound_of_inputs finiteness_branch_holds3 unipotent_word_reach unipotent_exponential_bounds

end PureShimura2.PadicLevelBounds
