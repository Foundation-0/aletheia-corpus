/- Reading edition
Builds a ring homomorphism from the function field into the quasi-periodic field by
sending each homogeneous fraction f/g to an element whose local values match the section
evaluations of f and g at every point.
-/

import Mathlib
import P.PureShimura.Q.QuasiPeriodicFieldsAndJetRows
import P.PureShimura.D.DerivationFramePullbackAlongAutomorphisms
import P.PureShimura.R.RegularSubringResidueAndDerivations
import P.PureShimura.C.ChartDimensionAndDirectionalDerivatives
import P.PureShimura.A.AlgebraicValuesAtSpecialPoints

set_option autoImplicit false
noncomputable section
namespace PureShimura2.matrixSubring2
open Matrix Filter Topology
open MatrixGroup (AuxiliaryBounds TorsionExponents Is AlgNumbers)

theorem mat_mem_level_three_congruence {T : AuxiliaryBounds} {D : Datum2} {o : TorsionExponents T D} {C : D.ThetaFamilyData} {m : T.termModel} (h : Is o 1 C 3 m) :
    ∀ γ ∈ m.Γ, ∃ β ∈ D.level2 3, o.mat γ = castMap2 β := by
  intro γ hγ
  obtain ⟨β, hβ, e⟩ := (h.level2 γ).1 hγ
  exact ⟨β, hβ, by rw [one_mul, mul_one] at e; rw [e]; rfl⟩

section
variable {D : Datum2} {K : scaleFactor5.LocalAlgebraicChart D} (μ : DifferentialFieldModel K)
def hasValueAt (y : Vec2 D.n ℝ) (a : μ.M) (z : ℂ) : Prop := a ∈ μ.O y ∧ μ.val y a = z
variable {μ} {y : Vec2 D.n ℝ} (hy : y ∈ D.X) {a a' : μ.M} {z z' : ℂ}
include hy
theorem hasValueAt.add (h : hasValueAt μ y a z) (h' : hasValueAt μ y a' z') : hasValueAt μ y (a + a') (z + z') :=
  let ⟨ε, e⟩ := (μ.hom y hy).1
  ⟨add_mem h.1 h'.1, (e (⟨a, h.1⟩ + ⟨a', h'.1⟩)).symm.trans (by rw [map_add, e, e, h.2, h'.2])⟩
theorem hasValueAt.mul (h : hasValueAt μ y a z) (h' : hasValueAt μ y a' z') : hasValueAt μ y (a * a') (z * z') :=
  let ⟨ε, e⟩ := (μ.hom y hy).1
  ⟨mul_mem h.1 h'.1, (e (⟨a, h.1⟩ * ⟨a', h'.1⟩)).symm.trans (by rw [map_mul, e, e, h.2, h'.2])⟩
theorem hasValueAt.const (z : ℂ) : hasValueAt μ y (algebraMap ℂ μ.M z) z :=
  let ⟨ε, e⟩ := (μ.hom y hy).1
  ⟨algebraMap_mem _ z, (e (algebraMap ℂ _ z)).symm.trans (ε.commutes z)⟩
theorem hasValueAt.topPath : hasValueAt μ y 0 0 := map_zero (algebraMap ℂ μ.M) ▸ hasValueAt.const hy 0
theorem hasValueAt.one2 : hasValueAt μ y 1 1 := map_one (algebraMap ℂ μ.M) ▸ hasValueAt.const hy 1
theorem hasValueAt.smul (s : ℂ) (h : hasValueAt μ y a z) : hasValueAt μ y (s • a) (s * z) :=
  Algebra.smul_def s a ▸ (hasValueAt.const hy s).mul hy h
theorem hasValueAt.neg2 (h : hasValueAt μ y a z) : hasValueAt μ y (-a) (-z) := by simpa using h.smul hy (-1)
theorem hasValueAt.discriminant_ne_zero_of_adjoint (h : hasValueAt μ y a z) (hz : z ≠ 0) : a ≠ 0 := by
  rintro rfl
  exact hz (h.2.symm.trans (hasValueAt.topPath hy).2)
theorem hasValueAt.inv2 (h : hasValueAt μ y a z) (hz : z ≠ 0) : hasValueAt μ y a⁻¹ z⁻¹ := by
  have m : a⁻¹ ∈ μ.O y := ((μ.hom y hy).2.2.2 a h.1).1 (h.2.symm ▸ hz)
  have p := h.mul hy (⟨m, rfl⟩ : hasValueAt μ y a⁻¹ (μ.val y a⁻¹))
  rw [mul_inv_cancel₀ (h.discriminant_ne_zero_of_adjoint hy hz)] at p
  refine ⟨m, ?_⟩
  have q : z * μ.val y a⁻¹ = 1 := p.2.symm.trans (hasValueAt.one2 hy).2
  exact eq_inv_of_mul_eq_one_right q
theorem hasValueAt.sum2 {ι : Type} {a : ι → μ.M} {z : ι → ℂ} (h : ∀ i, hasValueAt μ y (a i) (z i)) (s : Finset ι) :
    hasValueAt μ y (∑ i ∈ s, a i) (∑ i ∈ s, z i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using hasValueAt.topPath hy
  | cons i s m ih => rw [Finset.sum_cons, Finset.sum_cons]; exact (h i).add hy ih
theorem eq_of_eventually_common_value (h : ∀ᶠ x in 𝓝[D.X] y, ∃ z, hasValueAt μ x a z ∧ hasValueAt μ x a' z) : a = a' := by
  have e : ∀ᶠ x in 𝓝[D.X] y, hasValueAt μ x (a + -a') 0 := (h.and self_mem_nhdsWithin).mono fun x ⟨⟨z, p, q⟩, m⟩ =>
    add_neg_cancel z ▸ p.add m (q.neg2 m)
  exact add_neg_eq_zero.1 (((μ.hom y hy).2.2.2 _ (e.self_of_nhdsWithin hy).1).2.2.2.2.1 (e.mono fun x p => p.2))
end

section
variable {T : AuxiliaryBounds} {D : Datum2} (o : TorsionExponents T D)
def sectionEval (F : T.R) : Vec2 D.n ℝ → ℂ := fun y => T.ev (o.sec y) F
theorem sectionEval_mul (F G : T.R) (y : Vec2 D.n ℝ) : sectionEval o (F * G) y = sectionEval o F y * sectionEval o G y := map_mul _ _ _
theorem sectionEval_add (F G : T.R) (y : Vec2 D.n ℝ) : sectionEval o (F + G) y = sectionEval o F y + sectionEval o G y := map_add _ _ _
theorem sectionEval_one (y : Vec2 D.n ℝ) : sectionEval o 1 y = 1 := map_one _
theorem sectionEval_mem_growth_class {j : ℕ} {F : T.R} (hF : T.extendedDegree j F) : sectionEval o F ∈ D.polynomialGrowthFunctions := by
  obtain ⟨A, hA, hf⟩ := T.exists_finite_valuation_conditions F
  obtain ⟨M, hM, hM'⟩ := (o.op A).1 hA
  exact ((o.coordForm M j (sectionEval o F) hM).2 ⟨1, fun _ => 1, fun _ => F,
    fun _ => ⟨hF, fun a γ hγ e => hf a (hM' a γ hγ e)⟩, fun y _ => by simp [sectionEval]⟩).1
theorem pr_mem_domain2 (x : T.X) : o.pr x ∈ D.X := by rw [← o.im.1]; exact Set.mem_range_self x
theorem exists_unit_sec_pr_eq_smul (x : T.X) : ∃ s : ℂˣ, o.sec (o.pr x) = s • x :=
  (o.im.2 x (o.sec (o.pr x))).1 (o.sc _ (pr_mem_domain2 o x)).1.symm
theorem exists_unit_sectionEval_pr_eq (x : T.X) : ∃ s : ℂˣ, ∀ {j'} {F' : T.R}, T.extendedDegree j' F' →
    sectionEval o F' (o.pr x) = s.1 ^ j' * T.ev x F' := by
  obtain ⟨s, e⟩ := exists_unit_sec_pr_eq_smul o x
  exact ⟨s, fun {j'} {F'} h => by rw [sectionEval, e]; exact h s x⟩
theorem homogeneous_one3 : T.extendedDegree 0 (1 : T.R) := fun s x => by simp
theorem homogeneous_of_zero (j : ℕ) : T.extendedDegree j (0 : T.R) := fun s x => by simp
theorem homogeneous_mul2 {j j' : ℕ} {F G : T.R} (hF : T.extendedDegree j F) (hG : T.extendedDegree j' G) : T.extendedDegree (j + j') (F * G) := fun s x => by
  have a := hF s x
  have b := hG s x
  simp only at a b ⊢
  rw [map_mul, map_mul, a, b, pow_add]; ring
theorem homogeneous_add {j : ℕ} {F G : T.R} (hF : T.extendedDegree j F) (hG : T.extendedDegree j G) : T.extendedDegree j (F + G) := fun s x => by
  have a := hF s x
  have b := hG s x
  simp only at a b ⊢
  rw [map_add, map_add, a, b]; ring
theorem exists_ev_ne_zero_of_ne_zero {F : T.R} (h : F ≠ 0) : ∃ x, T.ev x F ≠ 0 := by
  by_contra hc
  push Not at hc
  have li := T.ind {F} ((linearIndepOn_singleton_iff AlgNumbers).2 h)
  exact (linearIndepOn_singleton_iff ℂ).1 li (funext hc)
end

section
variable {T : AuxiliaryBounds} {D : Datum2} (o : TorsionExponents T D) {K : scaleFactor5.LocalAlgebraicChart D} (μ : DifferentialFieldModel K)
def representsRatio (f g : T.R) (b : μ.M) : Prop := ∀ y ∈ D.X, sectionEval o g y ≠ 0 → hasValueAt μ y b (sectionEval o f y / sectionEval o g y)
variable {o μ}
theorem eventually_sectionEval_ne_zero (μ : DifferentialFieldModel K) {j : ℕ} {G : T.R} (hG : T.extendedDegree j G) {y : Vec2 D.n ℝ} (hy : y ∈ D.X) (h : sectionEval o G y ≠ 0) :
    ∀ᶠ x in 𝓝[D.X] y, sectionEval o G x ≠ 0 := by
  obtain ⟨c, hc⟩ := μ.denominator_mul_inv_height_pow_le _ (sectionEval_mem_growth_class o hG) _ (sectionEval_mem_growth_class o homogeneous_one3)
  have ev : ∀ x ∈ D.X, hasValueAt μ x c (sectionEval o G x) := fun x hx => by
    have := hc x hx (by rw [sectionEval_one]; exact one_ne_zero)
    exact ⟨this.1, by simpa [sectionEval_one] using this.2⟩
  have m := (ev y hy).inv2 hy h
  filter_upwards [((μ.hom y hy).2.2.2 _ m.1).2.2.1, self_mem_nhdsWithin] with x hx hX
  intro z
  have p := (ev x hX).mul hX (⟨hx, rfl⟩ : hasValueAt μ x c⁻¹ (μ.val x c⁻¹))
  rw [z, zero_mul, mul_inv_cancel₀ ((ev y hy).discriminant_ne_zero_of_adjoint hy h)] at p
  exact one_ne_zero (p.2.symm.trans (hasValueAt.one2 hX).2).symm
theorem exists_domain_sectionEval_ne_zero {j : ℕ} {G : T.R} (hG : T.extendedDegree j G) (h : G ≠ 0) : ∃ y ∈ D.X, sectionEval o G y ≠ 0 := by
  obtain ⟨x, hx⟩ := exists_ev_ne_zero_of_ne_zero h
  obtain ⟨s, hs⟩ := exists_unit_sectionEval_pr_eq o x
  exact ⟨o.pr x, pr_mem_domain2 o x, by rw [hs hG]; exact mul_ne_zero (pow_ne_zero _ s.ne_zero) hx⟩
theorem eq_of_represents_proportional_ratios {j j' : ℕ} {f g f' g' : T.R} (hg : T.extendedDegree j g) (hg' : T.extendedDegree j' g') (hgNe4 : g * g' ≠ 0)
    (e : f * g' = f' * g) {b b' : μ.M} (hb : representsRatio o μ f g b) (hb' : representsRatio o μ f' g' b') : b = b' := by
  obtain ⟨y, hy, hNonzero⟩ := exists_domain_sectionEval_ne_zero (homogeneous_mul2 hg hg') hgNe4
  refine eq_of_eventually_common_value hy ?_
  filter_upwards [eventually_sectionEval_ne_zero μ (homogeneous_mul2 hg hg') hy hNonzero, self_mem_nhdsWithin] with x hx hX
  rw [sectionEval_mul] at hx
  have h1 := left_ne_zero_of_mul hx
  have h2 := right_ne_zero_of_mul hx
  refine ⟨_, hb x hX h1, ?_⟩
  have := hb' x hX h2
  have v : sectionEval o f' x / sectionEval o g' x = sectionEval o f x / sectionEval o g x := by
    rw [div_eq_div_iff h2 h1, ← sectionEval_mul, ← sectionEval_mul, e]
  rwa [v] at this
theorem exists_represents_ratio {j j' : ℕ} {f g : T.R} (hf : T.extendedDegree j f) (hg : T.extendedDegree j' g) : ∃ b, representsRatio o μ f g b := by
  obtain ⟨b, hb⟩ := μ.denominator_mul_inv_height_pow_le _ (sectionEval_mem_growth_class o hf) _ (sectionEval_mem_growth_class o hg)
  exact ⟨b, fun y hy h => ⟨(hb y hy h).1, eq_div_of_mul_eq h (hb y hy h).2⟩⟩
end

section
variable {T : AuxiliaryBounds} {D : Datum2} (o : TorsionExponents T D) {K : scaleFactor5.LocalAlgebraicChart D} (μ : DifferentialFieldModel K)
def homogeneousFractionRep (a : T.F) (j : ℕ) (f g : T.R) : Prop := T.extendedDegree j f ∧ T.extendedDegree j g ∧ g ≠ 0 ∧ T.φ a = T.ι f / T.ι g
theorem fractionMap_ne_zero {g : T.R} (h : g ≠ 0) : T.ι g ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective T.R T.Ω)).2 h
theorem exists_homogeneous_fraction_rep (a : T.F) : ∃ j f g, homogeneousFractionRep a j f g := by
  obtain ⟨j, f, g, hf, hg, e⟩ := (T.mem_const_range_iff _).1 (RingHom.mem_range_self _ a)
  by_cases hgNe4 : g = 0
  · refine ⟨0, 0, 1, homogeneous_of_zero 0, homogeneous_one3, one_ne_zero, ?_⟩
    rw [e, hgNe4]; simp
  · exact ⟨j, f, g, hf, hg, hgNe4, e⟩
theorem cross_mul_eq_of_reps {a : T.F} {j j' : ℕ} {f g f' g' : T.R} (r : homogeneousFractionRep a j f g) (r' : homogeneousFractionRep a j' f' g') :
    f * g' = f' * g := by
  have := r.2.2.2.symm.trans r'.2.2.2
  rw [div_eq_div_iff (fractionMap_ne_zero r.2.2.1) (fractionMap_ne_zero r'.2.2.1), ← map_mul, ← map_mul] at this
  exact IsFractionRing.injective T.R T.Ω this
theorem rep_one : homogeneousFractionRep (1 : T.F) 0 1 1 := ⟨homogeneous_one3, homogeneous_one3, one_ne_zero, by simp⟩
theorem rep_zero2 : homogeneousFractionRep (0 : T.F) 0 0 1 := ⟨homogeneous_of_zero 0, homogeneous_one3, one_ne_zero, by simp⟩
theorem rep_mul2 {a a' : T.F} {j j' : ℕ} {f g f' g' : T.R} (r : homogeneousFractionRep a j f g) (r' : homogeneousFractionRep a' j' f' g') :
    homogeneousFractionRep (a * a') (j + j') (f * f') (g * g') :=
  ⟨homogeneous_mul2 r.1 r'.1, homogeneous_mul2 r.2.1 r'.2.1, mul_ne_zero r.2.2.1 r'.2.2.1, by
    rw [map_mul, r.2.2.2, r'.2.2.2, map_mul, map_mul, div_mul_div_comm]⟩
theorem rep_add2 {a a' : T.F} {j j' : ℕ} {f g f' g' : T.R} (r : homogeneousFractionRep a j f g) (r' : homogeneousFractionRep a' j' f' g') :
    homogeneousFractionRep (a + a') (j + j') (f * g' + f' * g) (g * g') :=
  ⟨homogeneous_add (homogeneous_mul2 r.1 r'.2.1) (add_comm j' j ▸ homogeneous_mul2 r'.1 r.2.1), homogeneous_mul2 r.2.1 r'.2.1,
    mul_ne_zero r.2.2.1 r'.2.2.1, by
    rw [map_add, r.2.2.2, r'.2.2.2, div_add_div _ _ (fractionMap_ne_zero r.2.2.1) (fractionMap_ne_zero r'.2.2.1), map_add, map_mul, map_mul,
      map_mul]; ring⟩
variable {o μ}
theorem representsRatio_mul {f g f' g' : T.R} {b b' : μ.M} (hb : representsRatio o μ f g b) (hb' : representsRatio o μ f' g' b') :
    representsRatio o μ (f * f') (g * g') (b * b') := fun y hy h => by
  rw [sectionEval_mul] at h
  have := (hb y hy (left_ne_zero_of_mul h)).mul hy (hb' y hy (right_ne_zero_of_mul h))
  rwa [div_mul_div_comm, ← sectionEval_mul, ← sectionEval_mul] at this
theorem representsRatio_add {f g f' g' : T.R} {b b' : μ.M} (hb : representsRatio o μ f g b) (hb' : representsRatio o μ f' g' b') :
    representsRatio o μ (f * g' + f' * g) (g * g') (b + b') := fun y hy h => by
  rw [sectionEval_mul] at h
  have h1 := left_ne_zero_of_mul h
  have h2 := right_ne_zero_of_mul h
  have := (hb y hy h1).add hy (hb' y hy h2)
  rw [div_add_div _ _ h1 h2] at this
  rw [sectionEval_add, sectionEval_mul, sectionEval_mul, sectionEval_mul]
  convert this using 2 <;> ring
theorem representsRatio_one : representsRatio o μ 1 1 1 := fun y hy _ => by rw [sectionEval_one, div_one]; exact hasValueAt.one2 hy
theorem representsRatio_zero : representsRatio o μ 0 1 0 := fun y hy _ => by
  rw [sectionEval_one, div_one, show sectionEval o 0 y = 0 from map_zero _]; exact hasValueAt.topPath hy
variable (o μ)
theorem exists_uniform_ratio_value (a : T.F) : ∃ b : μ.M, ∀ j f g, homogeneousFractionRep a j f g → representsRatio o μ f g b := by
  obtain ⟨j, f, g, r⟩ := exists_homogeneous_fraction_rep a
  obtain ⟨b, hb⟩ := exists_represents_ratio (o := o) (μ := μ) r.1 r.2.1
  refine ⟨b, fun j' f' g' r' => ?_⟩
  obtain ⟨b', hb'⟩ := exists_represents_ratio (o := o) (μ := μ) r'.1 r'.2.1
  rwa [eq_of_represents_proportional_ratios r.2.1 r'.2.1 (mul_ne_zero r.2.2.1 r'.2.2.1) (cross_mul_eq_of_reps r r') hb hb']
def liftValue2 (a : T.F) : μ.M := (exists_uniform_ratio_value o μ a).choose
theorem liftValue_represents (a : T.F) {j : ℕ} {f g : T.R} (r : homogeneousFractionRep a j f g) : representsRatio o μ f g (liftValue2 o μ a) :=
  (exists_uniform_ratio_value o μ a).choose_spec j f g r
def fieldEmbedding2 : T.F →+* μ.M where
  toFun := liftValue2 o μ
  map_one' := eq_of_represents_proportional_ratios homogeneous_one3 homogeneous_one3 (by simp) rfl (liftValue_represents o μ 1 rep_one) representsRatio_one
  map_zero' := eq_of_represents_proportional_ratios homogeneous_one3 homogeneous_one3 (by simp) rfl (liftValue_represents o μ 0 rep_zero2) representsRatio_zero
  map_mul' a a' := by
    obtain ⟨j, f, g, r⟩ := exists_homogeneous_fraction_rep a
    obtain ⟨j', f', g', r'⟩ := exists_homogeneous_fraction_rep a'
    have r2 := rep_mul2 r r'
    exact eq_of_represents_proportional_ratios r2.2.1 r2.2.1 (mul_ne_zero r2.2.2.1 r2.2.2.1) rfl (liftValue_represents o μ _ r2)
      (representsRatio_mul (liftValue_represents o μ a r) (liftValue_represents o μ a' r'))
  map_add' a a' := by
    obtain ⟨j, f, g, r⟩ := exists_homogeneous_fraction_rep a
    obtain ⟨j', f', g', r'⟩ := exists_homogeneous_fraction_rep a'
    have r2 := rep_add2 r r'
    exact eq_of_represents_proportional_ratios r2.2.1 r2.2.1 (mul_ne_zero r2.2.2.1 r2.2.2.1) rfl (liftValue_represents o μ _ r2)
      (representsRatio_add (liftValue_represents o μ a r) (liftValue_represents o μ a' r'))
theorem fieldEmbedding_represents (a : T.F) {j : ℕ} {f g : T.R} (r : homogeneousFractionRep a j f g) : representsRatio o μ f g (fieldEmbedding2 o μ a) :=
  liftValue_represents o μ a r
theorem hasValueAt_fieldEmbedding_of_val {x : T.X} {a : T.F} {z : ℂ} (h : Val ⊥ x a z) : hasValueAt μ (o.pr x) (fieldEmbedding2 o μ a) z := by
  obtain ⟨j, f, -, g, -, hf, hg, hx, e1, e2⟩ := h
  have hgNe4 : g ≠ 0 := fun h => hx (by rw [h, map_zero])
  have r : homogeneousFractionRep a j f g := ⟨hf, hg, hgNe4, eq_div_of_mul_eq (fractionMap_ne_zero hgNe4) e1⟩
  obtain ⟨s, hs⟩ := exists_unit_sectionEval_pr_eq o x
  have hgy : sectionEval o g (o.pr x) ≠ 0 := by rw [hs hg]; exact mul_ne_zero (pow_ne_zero _ s.ne_zero) hx
  have := fieldEmbedding_represents o μ a r _ (pr_mem_domain2 o x) hgy
  rw [hs hf, hs hg, mul_div_mul_left _ _ (pow_ne_zero _ s.ne_zero)] at this
  rwa [← eq_div_of_mul_eq hx e2] at this
end

section
variable {T : AuxiliaryBounds}
theorem homogeneous_prod3 {ι : Type} (s : Finset ι) {j : ι → ℕ} {g : ι → T.R} (h : ∀ i, T.extendedDegree (j i) (g i)) :
    T.extendedDegree (∑ i ∈ s, j i) (∏ i ∈ s, g i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using homogeneous_one3
  | cons i s m ih => rw [Finset.sum_cons, Finset.prod_cons]; exact homogeneous_mul2 (h i) ih
theorem eq_zero_of_independent_eval_sum {ι : Type} [Fintype ι] (z : ι → ℂ) (li : LinearIndependent AlgNumbers z) (F : ι → T.R)
    (h : ∀ x, ∑ i, z i * T.ev x (F i) = 0) : ∀ i, F i = 0 := by
  classical
  set V := Submodule.span AlgNumbers (Set.range F)
  haveI : FiniteDimensional AlgNumbers V := FiniteDimensional.span_of_finite AlgNumbers (Set.finite_range F)
  let b := Module.finBasis AlgNumbers V
  let e : Fin (Module.finrank AlgNumbers V) → T.R := fun k => (b k : T.R)
  have hInjE : Function.Injective e := Subtype.val_injective.comp b.injective
  have hLinIndep4 : LinearIndependent AlgNumbers e := b.linearIndependent.map' V.subtype V.ker_subtype
  have hEvLinIndep : LinearIndependent ℂ ((fun (f : T.R) (x : T.X) => T.ev x f) ∘ e) :=
    (linearIndepOn_range_iff hInjE (fun (f : T.R) (x : T.X) => T.ev x f)).1
      (T.ind (Set.range e) ((linearIndepOn_id_range_iff hInjE).2 hLinIndep4))
  have mF : ∀ i, F i ∈ V := fun i => Submodule.subset_span ⟨i, rfl⟩
  have hc : ∀ i, F i = ∑ k, (b.repr ⟨F i, mF i⟩ k) • e k := fun i => by
    have := congrArg Subtype.val (b.sum_repr ⟨F i, mF i⟩)
    rw [Submodule.coe_sum] at this
    simpa [e] using this.symm
  have key : ∀ k, ∑ i, b.repr ⟨F i, mF i⟩ k • z i = 0 := by
    refine Fintype.linearIndependent_iff.1 hEvLinIndep (fun k => ∑ i, b.repr ⟨F i, mF i⟩ k • z i) (funext fun x => ?_)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Function.comp_apply]
    rw [← h x]
    conv_rhs => enter [2, i]; rw [hc i, map_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_mul_assoc, mul_smul_comm]
  intro i
  rw [hc i]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [Fintype.linearIndependent_iff.1 li _ (key k) i, zero_smul]
end

section
variable {T : AuxiliaryBounds} {D : Datum2} (o : TorsionExponents T D) {K : scaleFactor5.LocalAlgebraicChart D} (μ : DifferentialFieldModel K)
theorem eq_zero_of_independent_embedding_sum (ι : Type) [Fintype ι] (z : ι → ℂ) (a : ι → T.F) (li : LinearIndependent AlgNumbers z)
    (h0 : ∑ i, z i • fieldEmbedding2 o μ (a i) = 0) : a = 0 := by
  classical
  choose j f g r using fun i => exists_homogeneous_fraction_rep (a i)
  set G := ∏ i, g i with hGEq2
  set F := fun i => f i * ∏ k ∈ Finset.univ.erase i, g k with hFDef
  have P0 : ∀ i, ∏ k ∈ Finset.univ.erase i, g k ≠ 0 := fun i => Finset.prod_ne_zero_iff.2 fun k _ => (r k).2.2.1
  have hG : T.extendedDegree (∑ k, j k) G := homogeneous_prod3 _ fun k => (r k).2.1
  have hGNe : G ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => (r k).2.2.1
  have hDivides : ∀ i, homogeneousFractionRep (a i) (∑ k, j k) (F i) G := fun i =>
    ⟨(Finset.add_sum_erase _ j (Finset.mem_univ i)) ▸ homogeneous_mul2 (r i).1 (homogeneous_prod3 _ fun k => (r k).2.1), hG, hGNe, by
      rw [hGEq2, ← Finset.mul_prod_erase _ g (Finset.mem_univ i), map_mul, map_mul,
        mul_div_mul_right _ _ (fractionMap_ne_zero (P0 i)), (r i).2.2.2]⟩
  choose e he using fun i => exists_represents_ratio (o := o) (μ := μ) (hDivides i).1 homogeneous_one3
  have hE : ∀ y ∈ D.X, hasValueAt μ y (∑ i, z i • e i) (∑ i, z i * sectionEval o (F i) y) := fun y hy => by
    have := hasValueAt.sum2 hy (fun i => (he i y hy (by rw [sectionEval_one]; exact one_ne_zero)).smul hy (z i)) Finset.univ
    simpa [sectionEval_one] using this
  obtain ⟨yWitness, hy0, hNonzero⟩ := exists_domain_sectionEval_ne_zero hG hGNe
  have hSumZero : ∑ i, z i • e i = 0 := by
    refine ((μ.hom yWitness hy0).2.2.2 _ (hE yWitness hy0).1).2.2.2.2.1 ?_
    filter_upwards [eventually_sectionEval_ne_zero μ hG hy0 hNonzero, self_mem_nhdsWithin] with y hy hY
    show μ.val y _ = 0
    rw [(hE y hY).2]
    have q := hasValueAt.sum2 hY (fun i => (fieldEmbedding_represents o μ (a i) (hDivides i) y hY hy).smul hY (z i)) Finset.univ
    rw [h0] at q
    have q0 : ∑ i, z i * (sectionEval o (F i) y / sectionEval o G y) = 0 := q.2.symm.trans (hasValueAt.topPath hY).2
    have : ∑ i, z i * sectionEval o (F i) y = sectionEval o G y * ∑ i, z i * (sectionEval o (F i) y / sectionEval o G y) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by field_simp
    rw [this, q0, mul_zero]
  have hEvalSum : ∀ x : T.X, ∑ i, z i * T.ev x (F i) = 0 := fun x => by
    obtain ⟨s, hs⟩ := exists_unit_sectionEval_pr_eq o x
    have hX := pr_mem_domain2 o x
    have v := (hasValueAt.topPath hX).2.symm.trans ((hSumZero ▸ hE _ hX).2)
    have e1 : ∑ i, z i * sectionEval o (F i) (o.pr x) = s.1 ^ (∑ k, j k) * ∑ i, z i * T.ev x (F i) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [hs (hDivides i).1]; ring
    rw [e1] at v
    exact (mul_eq_zero.1 v.symm).resolve_left (pow_ne_zero _ s.ne_zero)
  have hLinIndep := eq_zero_of_independent_eval_sum z li F hEvalSum
  funext i
  have hfZero : f i = 0 := (mul_eq_zero.1 (hLinIndep i)).resolve_right (P0 i)
  have := (r i).2.2.2
  rw [hfZero, map_zero, zero_div] at this
  exact T.φ.injective (this.trans (map_zero _).symm)
end

section
variable {T : AuxiliaryBounds} {D : Datum2} (o : TorsionExponents T D) {K : scaleFactor5.LocalAlgebraicChart D} (μ : DifferentialFieldModel K)
theorem mat_equivariant_basis_change (g : T.G) : D.EquivariantBasisChanges D (o.mat g) := by
  obtain ⟨d, hd⟩ := (o.inj.2 (o.mat g)).1 (Set.mem_range_self g)
  obtain ⟨-, hom, β, -, e1, -, -⟩ := hd
  have u : IsUnit (o.mat g) := (Matrix.isUnit_iff_isUnit_det _).2 (Matrix.isUnit_det_of_left_inverse e1)
  exact ⟨by simpa using Matrix.rank_of_isUnit _ u, rfl, hom⟩
theorem representsRatio_transport (g : T.G) {π' : μ.M ≃ₐ[ℂ] μ.M} (hp : μ.IsPullback2 (o.mat g) π') {j : ℕ} {f G : T.R} (hf : T.extendedDegree j f)
    (hG : T.extendedDegree j G) {b : μ.M} (hb : representsRatio o μ f G b) : representsRatio o μ (T.ρ g⁻¹ f) (T.ρ g⁻¹ G) (π' b) := by
  intro y hy h
  have hy' : realMatrix (o.mat g) *ᵥ y ∈ D.X := (P.hZero5 (mat_equivariant_basis_change o g)).2 y hy
  obtain ⟨s, hs, -⟩ := (o.sc y hy).2 g
  have key : ∀ {j'} {F : T.R}, T.extendedDegree j' F → sectionEval o (T.ρ g⁻¹ F) y * s.1 ^ j' = sectionEval o F (realMatrix (o.mat g) *ᵥ y) := by
    intro j' F hF
    have e1 : sectionEval o (T.ρ g⁻¹ F) y = T.ev (g • o.sec y) F := by
      rw [sectionEval]; have := T.ev_smul_action g⁻¹ F (g • o.sec y); rwa [inv_smul_smul] at this
    have e2 := hF s (g • o.sec y)
    simp only at e2
    rw [e1, sectionEval]
    change _ = T.ev (o.sec (normProduct.translateWitt (o.mat g) y)) F
    rw [hs, e2]; ring
  have hG' : sectionEval o G (realMatrix (o.mat g) *ᵥ y) ≠ 0 := by
    rw [← key hG]; exact mul_ne_zero h (pow_ne_zero _ s.ne_zero)
  have ev := hb _ hy' hG'
  have m : π' b ∈ μ.O y := ((hp b).2 y hy).1.2 ev.1
  refine ⟨m, ?_⟩
  rw [((hp _).2 y hy).2 m, ev.2, ← key hf, ← key hG, mul_div_mul_right _ _ (pow_ne_zero _ s.ne_zero)]
theorem exists_automorph_intertwining_embedding (g : T.G) (π : T.F →+* T.F) (hπ : encodedChartWitness g π) :
    ∃ π', μ.IsPullback2 (o.mat g) π' ∧ ∀ a, fieldEmbedding2 o μ (π a) = π' (fieldEmbedding2 o μ a) := by
  obtain ⟨π', hp⟩ := μ.pull _ (P.hZero5 (mat_equivariant_basis_change o g))
  have pull : μ.IsPullback2 (o.mat g) π' := fun a => ⟨fun x => by rw [(hp a).1, P.map_ofReal_realMatrix], (hp a).2⟩
  refine ⟨π', pull, fun a => ?_⟩
  obtain ⟨j, f, G, r⟩ := exists_homogeneous_fraction_rep a
  have can := o.can.1 g⁻¹
  have r' : homogeneousFractionRep (π a) j (T.ρ g⁻¹ f) (T.ρ g⁻¹ G) := ⟨can.2.1 j f r.1, can.2.1 j G r.2.1,
    (map_ne_zero_iff _ (AlgEquiv.injective _)).2 r.2.2.1, by
      rw [hπ a, r.2.2.2, map_div₀]; simp only [AuxiliaryBounds.ext, IsFractionRing.ringEquivOfRingEquiv_algebraMap]; rfl⟩
  refine eq_of_represents_proportional_ratios r'.2.1 r'.2.1 (mul_ne_zero r'.2.2.1 r'.2.2.1) rfl (fieldEmbedding_represents o μ _ r') ?_
  intro y hy h
  have hy' : realMatrix (o.mat g) *ᵥ y ∈ D.X := (P.hZero5 (mat_equivariant_basis_change o g)).2 y hy
  obtain ⟨s, hs, -⟩ := (o.sc y hy).2 g
  have key : ∀ {j'} {F : T.R}, T.extendedDegree j' F → sectionEval o (T.ρ g⁻¹ F) y * s.1 ^ j' = sectionEval o F (realMatrix (o.mat g) *ᵥ y) := by
    intro j' F hF
    have e1 : sectionEval o (T.ρ g⁻¹ F) y = T.ev (g • o.sec y) F := by
      rw [sectionEval]; have := T.ev_smul_action g⁻¹ F (g • o.sec y); rwa [inv_smul_smul] at this
    have e2 := hF s (g • o.sec y)
    simp only at e2
    rw [e1, sectionEval]
    change _ = T.ev (o.sec (normProduct.translateWitt (o.mat g) y)) F
    rw [hs, e2]; ring
  have hG' : sectionEval o G (realMatrix (o.mat g) *ᵥ y) ≠ 0 := by
    rw [← key r.2.1]; exact mul_ne_zero h (pow_ne_zero _ s.ne_zero)
  have ev := fieldEmbedding_represents o μ a r _ hy' hG'
  have m : π' (fieldEmbedding2 o μ a) ∈ μ.O y := ((hp _).2 y hy).1.2 ev.1
  refine ⟨m, ?_⟩
  rw [((hp _).2 y hy).2 m, ev.2, ← key r.1, ← key r.2.1, mul_div_mul_right _ _ (pow_ne_zero _ s.ne_zero)]
end

section
variable {D : Datum2}
theorem arithmeticAction_mul9 (γ δ : IntGL D.n) (J : Vec2 D.n ℝ) : act2 (γ * δ) J = act2 γ (act2 δ J) := by
  have : (γ.1 * δ.1).map (Int.cast : ℤ → ℝ) = γ.1.map (Int.cast : ℤ → ℝ) * δ.1.map (Int.cast : ℤ → ℝ) :=
    Matrix.map_mul (L := γ.1) (M := δ.1) (f := Int.castRingHom ℝ)
  simp only [act2, Units.val_mul, this, mulVec_mulVec]
theorem arithmeticAction_one7 (J : Vec2 D.n ℝ) : act2 (1 : IntGL D.n) J = J := by
  simp [act2]
def domainStabilizer (D : Datum2) : Subgroup (IntGL D.n) where
  carrier := {γ | IsAut2 D.L D.y₀ γ}
  one_mem' := ⟨fun x => by simp, by ext J; simp [arithmeticAction_one7]⟩
  mul_mem' := by
    intro γ δ hγ hδ
    refine ⟨fun x => ?_, ?_⟩
    · rw [Units.val_mul, mul_assoc, hδ.1 x, ← mul_assoc, hγ.1, mul_assoc, mulVec_mulVec]
    · have : act2 (γ * δ) = act2 γ ∘ act2 δ := funext fun J => arithmeticAction_mul9 γ δ J
      rw [this, Set.image_comp, hδ.2, hγ.2]
  inv_mem' := by
    intro γ hγ
    have e1 : ∀ J, act2 γ⁻¹ (act2 γ J) = J := fun J => by rw [← arithmeticAction_mul9, inv_mul_cancel, arithmeticAction_one7]
    refine ⟨fun x => ?_, ?_⟩
    · have h := hγ.1 (γ⁻¹.1 *ᵥ x)
      rw [mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec] at h
      calc γ⁻¹.1 * ad D.L ℤ x = γ⁻¹.1 * (ad D.L ℤ x * γ.1) * γ⁻¹.1 := by
            rw [mul_assoc _ _ γ⁻¹.1, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
        _ = ad D.L ℤ (γ⁻¹.1 *ᵥ x) * γ⁻¹.1 := by
            rw [← h, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
    · conv_lhs => rw [← hγ.2]
      rw [← Set.image_comp]
      exact (congrArg (· '' hermitianDomain2 D.L D.y₀) (funext e1)).trans (Set.image_id _)
theorem congruence_le_domainStabilizer {M : ℕ} : D.level2 M ≤ domainStabilizer D := Subgroup.closure_le _ |>.2 fun _ h => h.1
theorem ad_int_cast_rat (v : Vec2 D.n ℤ) : (ad D.L ℤ v).map (Int.cast : ℤ → ℚ) = ad D.L ℚ (fun i => (v i : ℚ)) := by
  ext i j
  simp only [ad, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul,
    Int.cast_id]
theorem matrix_int_cast_mul (A B : SquareMatrix D.n ℤ) : (A * B).map (Int.cast : ℤ → ℚ) = A.map Int.cast * B.map Int.cast :=
  Matrix.map_mul (L := A) (M := B) (f := Int.castRingHom ℚ)
theorem domain_hom_of_aut {γ : IntGL D.n} (h : IsAut2 D.L D.y₀ γ) : D.Hom D (normProduct.queryKey γ.1) := by
  refine ⟨fun x => ?_, fun y hy => ?_⟩
  · have hi : ∀ i, normProduct.queryKey γ.1 * (D.L.c i).map (Int.cast : ℤ → ℚ) =
        ad D.L ℚ (normProduct.queryKey γ.1 *ᵥ Pi.single i 1) * normProduct.queryKey γ.1 := fun i => by
      have := congrArg (Matrix.map · (Int.cast : ℤ → ℚ)) (h.1 (Pi.single i 1))
      simp only [matrix_int_cast_mul, ad_int_cast_rat] at this
      have e1 : (fun k => ((Pi.single i (1 : ℤ) : Vec2 D.n ℤ) k : ℚ)) = Pi.single i 1 := by
        ext k; simp [Pi.single_apply]
      have e2 : (fun k => ((γ.1 *ᵥ Pi.single i 1) k : ℚ)) = normProduct.queryKey γ.1 *ᵥ Pi.single i 1 := by
        ext k; simp [normProduct.queryKey, mulVec, dotProduct, Pi.single_apply]
      have hAdSingle : ad D.L ℚ (Pi.single i 1) = (D.L.c i).map Int.cast := by
        simp [ad, Pi.single_apply]
      rw [e1, e2, hAdSingle] at this
      exact this
    have ex : ad D.L ℚ x = ∑ i, x i • (D.L.c i).map (Int.cast : ℤ → ℚ) := rfl
    have hAdSum : ∀ w : Vec2 D.n ℚ, ad D.L ℚ w = ∑ i, w i • (D.L.c i).map (Int.cast : ℤ → ℚ) := fun _ => rfl
    rw [ex, Matrix.mul_sum, hAdSum, Finset.sum_mul]
    simp_rw [Matrix.mul_smul, hi, hAdSum, Finset.sum_mul, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [smul_mul_assoc, smul_smul, ← Finset.sum_smul]
    congr 1
    simp [mulVec, dotProduct, Pi.single_apply, mul_comm]
  · have e : (normProduct.queryKey γ.1).map (Rat.cast : ℚ → ℝ) *ᵥ y = act2 γ y := by
      simp only [act2]; congr 1 <;> ext i k <;> simp [normProduct.queryKey]
    rw [e]
    have : act2 γ y ∈ act2 γ '' hermitianDomain2 D.L D.y₀ := ⟨y, hy, rfl⟩
    rwa [h.2] at this
end

section
variable {T : AuxiliaryBounds} {D : Datum2} (o : TorsionExponents T D) {K : scaleFactor5.LocalAlgebraicChart D} (μ : DifferentialFieldModel K)
theorem exists_plane_model_automorph (g : T.G) : ∃ π, μ.IsPullback2 (o.mat g) π := by
  obtain ⟨π', hp⟩ := μ.pull _ (P.hZero5 (mat_equivariant_basis_change o g))
  exact ⟨π', fun a => ⟨fun x => by rw [(hp a).1, P.map_ofReal_realMatrix], (hp a).2⟩⟩
theorem exists_monodromy_of_congruence {C : D.ThetaFamilyData} {m : T.termModel} (hm : Is o 1 C 3 m) {γ : IntGL D.n} (hγ : γ ∈ D.level2 3) :
    ∃ g ∈ m.Γ, o.mat g = normProduct.queryKey γ.1 := by
  have ha : γ ∈ domainStabilizer D := congruence_le_domainStabilizer hγ
  have hb : γ⁻¹ ∈ domainStabilizer D := (domainStabilizer D).inv_mem ha
  have hk : normProduct.IsBoundedIsogeny D D 1 (normProduct.queryKey γ.1) := by
    refine ⟨one_pos, domain_hom_of_aut ha, normProduct.queryKey γ⁻¹.1, domain_hom_of_aut hb, ?_, ?_, fun i j => ⟨?_, ?_⟩⟩
    · rw [normProduct.queryKey, normProduct.queryKey, ← matrix_int_cast_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one]
      exact Matrix.map_one _ Int.cast_zero Int.cast_one
    · rw [normProduct.queryKey, normProduct.queryKey, ← matrix_int_cast_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one]
      exact Matrix.map_one _ Int.cast_zero Int.cast_one
    · simp [normProduct.queryKey]
    · simp [normProduct.queryKey]
  obtain ⟨g, hg⟩ := (o.inj.2 _).2 ⟨1, hk⟩
  exact ⟨g, (hm.level2 g).2 ⟨γ, hγ, by rw [one_mul, mul_one, hg]⟩, hg⟩
theorem homogeneous_pow6 {d : ℕ} {f : T.R} (h : T.extendedDegree d f) (j : ℕ) : T.extendedDegree (d * j) (f ^ j) := by
  induction j with
  | zero => simpa using homogeneous_one3
  | succ j ih => rw [pow_succ, Nat.mul_succ]; exact homogeneous_mul2 ih h
theorem exists_span_denominator_of_invariant {C : D.ThetaFamilyData} {m : T.termModel} (hm : Is o 1 C 3 m) (x : T.X) (a : μ.M) (ha : a ∈ μ.O (o.pr x))
    (hinv : ∀ γ ∈ m.Γ, ∀ π, μ.IsPullback2 (o.mat γ) π → π a = a) :
    ∃ g ∈ Submodule.span ℂ (fieldEmbedding2 o μ '' {f | ∃ z, Val m.Γ x f z}), μ.val (o.pr x) g ≠ 0 ∧
      a * g ∈ Submodule.span ℂ (fieldEmbedding2 o μ '' {f | ∃ z, Val m.Γ x f z}) := by
  classical
  have hy := pr_mem_domain2 o x
  have hfix : ∀ γ ∈ D.level2 3, ∀ x' ∈ D.X, a ∈ μ.O x' → a ∈ μ.O (act2 γ x') →
      μ.val (act2 γ x') a = μ.val x' a := by
    intro γ hγ x' hx' h1 h2
    obtain ⟨g, hg, hgSpec⟩ := exists_monodromy_of_congruence o hm hγ
    obtain ⟨π, hp⟩ := exists_plane_model_automorph o μ g
    have e : realMatrix (o.mat g) *ᵥ x' = act2 γ x' := by
      rw [hgSpec]; simp only [act2]; congr 1 <;> ext i k <;> simp [realMatrix, normProduct.queryKey]
    have fa := hinv g hg π hp
    have m1 : π a ∈ μ.O x' := ((hp a).2 x' hx').1.2 (e ▸ h2)
    rw [← e, ← ((hp a).2 x' hx').2 m1, fa]
  obtain ⟨j, f, g, hf, hg, gy, hQuotient2⟩ := μ.exists_ratio_of_level_invariant 3 T.k (by norm_num) (by norm_num) T.kpos _ hy a ha hfix
  obtain ⟨l, c, F, hF, hfRep⟩ := (o.coordForm 3 j f (by norm_num)).1 hf
  obtain ⟨l', c', G, hG, hCoordRep⟩ := (o.coordForm 3 j g (by norm_num)).1 hg
  have eq_on_invariants_of_eq_coords : ∀ {H : T.R}, (∀ a', ∀ γ ∈ D.level2 3, o.mat a' = normProduct.queryKey γ.1 → T.ρ a' H = H) → H ∈ T.fixedPoints m.Γ :=
    fun h g' hg' => by
      obtain ⟨γ, hγ, e⟩ := (hm.level2 g').1 hg'
      exact h g' γ hγ (by rw [one_mul, mul_one] at e; exact e)
  obtain ⟨idx25, hEvNe⟩ : ∃ i, T.ev x (m.z i) ≠ 0 := by
    obtain ⟨⟨c0, hc0, hsupp⟩, -⟩ := (m.periodPoints2 fun i => T.ev x (m.z i)).1 ⟨x, rfl⟩
    have hcZeroNe : c0 ≠ 0 := by
      rintro rfl
      have := m.mapSub.2 0 hc0
      simp at this
      exact (ne_of_lt m.mapSub.1) this
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.2 hcZeroNe
    exact ⟨i, hsupp i hi⟩
  have hDataZ : T.extendedDegree j (m.z idx25 ^ j) := by simpa using homogeneous_pow6 (m.hOneLeZ2 idx25) j
  have hZMem : m.z idx25 ∈ T.fixedPoints m.Γ := (m.full _).2 (Algebra.subset_adjoin ⟨idx25, rfl⟩)
  have hPowMem10 : m.z idx25 ^ j ∈ T.fixedPoints m.Γ := fun g' hg' => by rw [map_pow, hZMem g' hg']
  have hEvPowNe2 : T.ev x (m.z idx25 ^ j) ≠ 0 := by rw [map_pow]; exact pow_ne_zero _ hEvNe
  have hPowNe7 : m.z idx25 ^ j ≠ 0 := fun h => hEvPowNe2 (by rw [h, map_zero])
  have hLift7 : ∀ H, T.extendedDegree j H → H ∈ T.fixedPoints m.Γ → ∃ b : T.F,
      Val m.Γ x b (T.ev x H / T.ev x (m.z idx25 ^ j)) ∧ homogeneousFractionRep b j H (m.z idx25 ^ j) := fun H hH hHVal => by
    obtain ⟨b, hb⟩ := (T.mem_const_range_iff _).2 ⟨j, H, m.z idx25 ^ j, hH, hDataZ, rfl⟩
    exact ⟨b, ⟨j, H, hHVal, m.z idx25 ^ j, hPowMem10, hH, hDataZ, hEvPowNe2, by rw [hb]; exact div_mul_cancel₀ _ (fractionMap_ne_zero hPowNe7),
      div_mul_cancel₀ _ hEvPowNe2⟩, hH, hDataZ, hPowNe7, hb⟩
  choose numCoeffs hbF using fun i => hLift7 (F i) (hF i).1 (eq_on_invariants_of_eq_coords (hF i).2)
  choose bG hbG using fun i => hLift7 (G i) (hG i).1 (eq_on_invariants_of_eq_coords (hG i).2)
  have hMemSpan : ∀ b, (∃ z, Val m.Γ x b z) →
      fieldEmbedding2 o μ b ∈ Submodule.span ℂ (fieldEmbedding2 o μ '' {f | ∃ z, Val m.Γ x f z}) :=
    fun b h => Submodule.subset_span ⟨b, h, rfl⟩
  have hSumMem := Submodule.sum_mem (Submodule.span ℂ (fieldEmbedding2 o μ '' {f | ∃ z, Val m.Γ x f z}))
    (t := Finset.univ) (f := fun i => c' i • fieldEmbedding2 o μ (bG i)) fun i _ => Submodule.smul_mem _ _ (hMemSpan _ ⟨_, (hbG i).1⟩)
  have hSumMem2 := Submodule.sum_mem (Submodule.span ℂ (fieldEmbedding2 o μ '' {f | ∃ z, Val m.Γ x f z}))
    (t := Finset.univ) (f := fun i => c i • fieldEmbedding2 o μ (numCoeffs i)) fun i _ => Submodule.smul_mem _ _ (hMemSpan _ ⟨_, (hbF i).1⟩)
  have hDenomRep : ∀ x' ∈ D.X, sectionEval o (m.z idx25 ^ j) x' ≠ 0 →
      hasValueAt μ x' (∑ i, c' i • fieldEmbedding2 o μ (bG i)) (g x' / sectionEval o (m.z idx25 ^ j) x') := fun x' hx' hz => by
    have := hasValueAt.sum2 hx' (fun i => (fieldEmbedding_represents o μ _ (hbG i).2 x' hx' hz).smul hx' (c' i)) Finset.univ
    rw [hCoordRep x' hx', Finset.sum_div]
    have e : ∑ i, c' i * T.ev (o.sec x') (G i) / sectionEval o (m.z idx25 ^ j) x' =
        ∑ i, c' i * (sectionEval o (G i) x' / sectionEval o (m.z idx25 ^ j) x') :=
      Finset.sum_congr rfl fun i _ => mul_div_assoc _ _ _
    rw [e]; exact this
  have hNumRep : ∀ x' ∈ D.X, sectionEval o (m.z idx25 ^ j) x' ≠ 0 →
      hasValueAt μ x' (∑ i, c i • fieldEmbedding2 o μ (numCoeffs i)) (f x' / sectionEval o (m.z idx25 ^ j) x') := fun x' hx' hz => by
    have := hasValueAt.sum2 hx' (fun i => (fieldEmbedding_represents o μ _ (hbF i).2 x' hx' hz).smul hx' (c i)) Finset.univ
    rw [hfRep x' hx', Finset.sum_div]
    have e : ∑ i, c i * T.ev (o.sec x') (F i) / sectionEval o (m.z idx25 ^ j) x' =
        ∑ i, c i * (sectionEval o (F i) x' / sectionEval o (m.z idx25 ^ j) x') :=
      Finset.sum_congr rfl fun i _ => mul_div_assoc _ _ _
    rw [e]; exact this
  have hProjNe : sectionEval o (m.z idx25 ^ j) (o.pr x) ≠ 0 := by
    obtain ⟨s, hs⟩ := exists_unit_sectionEval_pr_eq o x
    rw [hs hDataZ]; exact mul_ne_zero (pow_ne_zero _ s.ne_zero) hEvPowNe2
  have e : a * ∑ i, c' i • fieldEmbedding2 o μ (bG i) = ∑ i, c i • fieldEmbedding2 o μ (numCoeffs i) := by
    refine eq_of_eventually_common_value hy ?_
    filter_upwards [eventually_sectionEval_ne_zero μ hDataZ hy hProjNe, self_mem_nhdsWithin, ((μ.hom _ hy).2.2.2 a ha).2.2.1] with x' hz hX haBound4
    refine ⟨_, hasValueAt.mul hX (⟨haBound4, rfl⟩ : hasValueAt μ x' a (μ.val x' a)) (hDenomRep x' hX hz), ?_⟩
    convert hNumRep x' hX hz using 1
    rw [← hQuotient2 x' hX haBound4, mul_div_assoc]
  exact ⟨_, hSumMem, by rw [(hDenomRep _ hy hProjNe).2]; exact div_ne_zero gy hProjNe, e ▸ hSumMem2⟩
end

section
variable {T : AuxiliaryBounds} {D : Datum2} (o : TorsionExponents T D) {K : scaleFactor5.LocalAlgebraicChart D} (μ : DifferentialFieldModel K)
theorem exists_mat_of_mem_stabilizer {γ : IntGL D.n} (ha : γ ∈ domainStabilizer D) : ∃ g, o.mat g = normProduct.queryKey γ.1 := by
  have hb : γ⁻¹ ∈ domainStabilizer D := (domainStabilizer D).inv_mem ha
  have hk : normProduct.IsBoundedIsogeny D D 1 (normProduct.queryKey γ.1) := by
    refine ⟨one_pos, domain_hom_of_aut ha, normProduct.queryKey γ⁻¹.1, domain_hom_of_aut hb, ?_, ?_, fun i j => ⟨?_, ?_⟩⟩
    · rw [normProduct.queryKey, normProduct.queryKey, ← matrix_int_cast_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one]
      exact Matrix.map_one _ Int.cast_zero Int.cast_one
    · rw [normProduct.queryKey, normProduct.queryKey, ← matrix_int_cast_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one]
      exact Matrix.map_one _ Int.cast_zero Int.cast_one
    · simp [normProduct.queryKey]
    · simp [normProduct.queryKey]
  exact (o.inj.2 _).2 ⟨1, hk⟩
theorem exists_rational_constant_rep (q : AlgNumbers) : ∃ e : T.F, homogeneousFractionRep e 0 (algebraMap AlgNumbers T.R q) 1 ∧ fieldEmbedding2 o μ e = algebraMap ℂ μ.M (q : ℂ) := by
  have hq : T.extendedDegree 0 (algebraMap AlgNumbers T.R q) := fun s x => by simp
  obtain ⟨e, he⟩ := (T.mem_const_range_iff _).2 ⟨0, algebraMap AlgNumbers T.R q, 1, hq, homogeneous_one3, rfl⟩
  have r : homogeneousFractionRep e 0 (algebraMap AlgNumbers T.R q) 1 := ⟨hq, homogeneous_one3, one_ne_zero, he⟩
  refine ⟨e, r, eq_of_represents_proportional_ratios homogeneous_one3 homogeneous_one3 (by simp) rfl (fieldEmbedding_represents o μ e r) fun y hy _ => ?_⟩
  rw [sectionEval_one, div_one]
  have : sectionEval o (algebraMap AlgNumbers T.R q) y = (q : ℂ) := by simp [sectionEval]
  rw [this]; exact hasValueAt.const hy _
theorem exists_level_preserving_values (a : T.F) : ∃ N, 0 < N ∧ 3 ∣ N ∧ ∀ γ ∈ D.level2 N, ∀ x' ∈ D.X, fieldEmbedding2 o μ a ∈ μ.O x' →
    fieldEmbedding2 o μ a ∈ μ.O (act2 γ x') → μ.val (act2 γ x') (fieldEmbedding2 o μ a) = μ.val x' (fieldEmbedding2 o μ a) := by
  obtain ⟨j, F, G, r⟩ := exists_homogeneous_fraction_rep a
  obtain ⟨A1, hA1, h1⟩ := T.exists_finite_valuation_conditions F
  obtain ⟨A2, hA2, h2⟩ := T.exists_finite_valuation_conditions G
  obtain ⟨M, hM, hM'⟩ := (o.op _).1 ((T.up A1 hA1).2.1 A2 hA2)
  refine ⟨3 * M, by omega, dvd_mul_right 3 M, fun γ hγ x' hx' hXArg _ => ?_⟩
  have hMemPrincipal : γ ∈ D.level2 M := by
    unfold Datum2.level2 at hγ ⊢
    refine Subgroup.closure_mono ?_ hγ
    rintro δ ⟨h1, h2⟩
    exact ⟨h1, fun i k => dvd_trans (Int.natCast_dvd_natCast.2 (dvd_mul_left M 3)) (h2 i k)⟩
  obtain ⟨g, hg⟩ := exists_mat_of_mem_stabilizer o (congruence_le_domainStabilizer hγ)
  have hgMemInf : g ∈ A1 ⊓ A2 := hM' g γ hMemPrincipal hg
  have hInvMem11 : g⁻¹ ∈ A1 ⊓ A2 := inv_mem hgMemInf
  obtain ⟨π', hp⟩ := exists_plane_model_automorph o μ g
  have q := representsRatio_transport o μ g hp r.1 r.2.1 (fieldEmbedding_represents o μ a r)
  rw [h1 _ hInvMem11.1, h2 _ hInvMem11.2] at q
  have fix : π' (fieldEmbedding2 o μ a) = fieldEmbedding2 o μ a :=
    eq_of_represents_proportional_ratios r.2.1 r.2.1 (mul_ne_zero r.2.2.1 r.2.2.1) rfl q (fieldEmbedding_represents o μ a r)
  have e : realMatrix (o.mat g) *ᵥ x' = act2 γ x' := by
    rw [hg]; simp only [act2]; congr 1 <;> ext i k <;> simp [realMatrix, normProduct.queryKey]
  have m1 : π' (fieldEmbedding2 o μ a) ∈ μ.O x' := fix.symm ▸ hXArg
  rw [← e, ← ((hp _).2 x' hx').2 m1, fix]
theorem exists_rational_basis_decomposition {ι : Type} [Fintype ι] (u : ι → ℂ) : ∃ (r : ℕ) (w : Fin r → ℂ) (cf : ι → Fin r → AlgNumbers),
    LinearIndependent AlgNumbers w ∧ ∀ i, u i = ∑ k, (cf i k : ℂ) * w k := by
  classical
  set V := Submodule.span AlgNumbers (Set.range u)
  haveI : FiniteDimensional AlgNumbers V := FiniteDimensional.span_of_finite AlgNumbers (Set.finite_range u)
  let b := Module.finBasis AlgNumbers V
  refine ⟨_, fun k => (b k : ℂ), fun i k => b.repr ⟨u i, Submodule.subset_span ⟨i, rfl⟩⟩ k,
    b.linearIndependent.map' V.subtype V.ker_subtype, fun i => ?_⟩
  have := congrArg Subtype.val (b.sum_repr ⟨u i, Submodule.subset_span ⟨i, rfl⟩⟩)
  rw [Submodule.coe_sum] at this
  simp only [Submodule.coe_smul, Algebra.smul_def, IntermediateField.algebraMap_apply] at this
  exact this.symm
theorem sum_weighted_sum_swap2 {R ι κ : Type} [CommRing R] [Fintype ι] [Fintype κ] (W : κ → R) (Db : ι → κ → R) (B : ι → R) (P : R) :
    ∑ k, W k * (P * ∑ i, Db i k * B i) = P * ∑ i, (∑ k, Db i k * W k) * B i := by
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
theorem homogeneous_finset_sum {ι : Type} (s : Finset ι) {j : ℕ} {h : ι → T.R} (hh : ∀ i, T.extendedDegree j (h i)) : T.extendedDegree j (∑ i ∈ s, h i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using homogeneous_of_zero j
  | cons i s m ih => rw [Finset.sum_cons]; exact homogeneous_add (hh i) ih
theorem sum_mul_div_eq_div {ι : Type} [Fintype ι] {F : Type} [Field F] (u v : ι → F) (Z : F) :
    ∑ i, u i * (v i / Z) = (∑ i, u i * v i) / Z := by
  rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => (mul_div_assoc _ _ _).symm
theorem val_of_hasValueAt_embedding {C : D.ThetaFamilyData} {m : T.termModel} (hm : Is o 1 C 3 m) {x : T.X} {a : T.F} {z : ℂ}
    (h : hasValueAt μ (o.pr x) (fieldEmbedding2 o μ a) z) : Val ⊥ x a z := by
  classical
  have hy := pr_mem_domain2 o x
  obtain ⟨N, hN, h3, hfix⟩ := exists_level_preserving_values o μ a
  obtain ⟨j, f, g, hf, hg, gy, hQuotient2⟩ := μ.exists_ratio_of_level_invariant N T.k hN h3 T.kpos _ hy _ h.1 hfix
  obtain ⟨l, c, F, hF, hfRep⟩ := (o.coordForm N j f hN).1 hf
  obtain ⟨l', c', G, hG, hCoordRep⟩ := (o.coordForm N j g hN).1 hg
  obtain ⟨idx25, hEvNe⟩ : ∃ i, T.ev x (m.z i) ≠ 0 := by
    obtain ⟨⟨c0, hc0, hsupp⟩, -⟩ := (m.periodPoints2 fun i => T.ev x (m.z i)).1 ⟨x, rfl⟩
    have hcZeroNe : c0 ≠ 0 := by
      rintro rfl
      have := m.mapSub.2 0 hc0
      simp at this
      exact (ne_of_lt m.mapSub.1) this
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.2 hcZeroNe
    exact ⟨i, hsupp i hi⟩
  have hDataZ : T.extendedDegree j (m.z idx25 ^ j) := by simpa using homogeneous_pow6 (m.hOneLeZ2 idx25) j
  have hEvPowNe2 : T.ev x (m.z idx25 ^ j) ≠ 0 := by rw [map_pow]; exact pow_ne_zero _ hEvNe
  have hPowNe7 : m.z idx25 ^ j ≠ 0 := fun h => hEvPowNe2 (by rw [h, map_zero])
  have hLift7 : ∀ H, T.extendedDegree j H → ∃ b : T.F, homogeneousFractionRep b j H (m.z idx25 ^ j) := fun H hH => by
    obtain ⟨b, hb⟩ := (T.mem_const_range_iff _).2 ⟨j, H, m.z idx25 ^ j, hH, hDataZ, rfl⟩
    exact ⟨b, hH, hDataZ, hPowNe7, hb⟩
  choose numCoeffs hbF using fun i => hLift7 (F i) (hF i).1
  choose bG hbG using fun i => hLift7 (G i) (hG i).1
  have hDenomRep : ∀ x' ∈ D.X, sectionEval o (m.z idx25 ^ j) x' ≠ 0 →
      hasValueAt μ x' (∑ i, c' i • fieldEmbedding2 o μ (bG i)) (g x' / sectionEval o (m.z idx25 ^ j) x') := fun x' hx' hz => by
    have := hasValueAt.sum2 hx' (fun i => (fieldEmbedding_represents o μ _ (hbG i) x' hx' hz).smul hx' (c' i)) Finset.univ
    rw [hCoordRep x' hx', ← sum_mul_div_eq_div]; exact this
  have hNumRep : ∀ x' ∈ D.X, sectionEval o (m.z idx25 ^ j) x' ≠ 0 →
      hasValueAt μ x' (∑ i, c i • fieldEmbedding2 o μ (numCoeffs i)) (f x' / sectionEval o (m.z idx25 ^ j) x') := fun x' hx' hz => by
    have := hasValueAt.sum2 hx' (fun i => (fieldEmbedding_represents o μ _ (hbF i) x' hx' hz).smul hx' (c i)) Finset.univ
    rw [hfRep x' hx', ← sum_mul_div_eq_div]; exact this
  obtain ⟨s, hs⟩ := exists_unit_sectionEval_pr_eq o x
  have hProjNe : sectionEval o (m.z idx25 ^ j) (o.pr x) ≠ 0 := by
    rw [hs hDataZ]; exact mul_ne_zero (pow_ne_zero _ s.ne_zero) hEvPowNe2
  have morphism_id : fieldEmbedding2 o μ a * ∑ i, c' i • fieldEmbedding2 o μ (bG i) = ∑ i, c i • fieldEmbedding2 o μ (numCoeffs i) := by
    refine eq_of_eventually_common_value hy ?_
    filter_upwards [eventually_sectionEval_ne_zero μ hDataZ hy hProjNe, self_mem_nhdsWithin, ((μ.hom _ hy).2.2.2 _ h.1).2.2.1] with x' hz hX haBound4
    refine ⟨_, hasValueAt.mul hX (⟨haBound4, rfl⟩ : hasValueAt μ x' (fieldEmbedding2 o μ a) (μ.val x' (fieldEmbedding2 o μ a))) (hDenomRep x' hX hz), ?_⟩
    convert hNumRep x' hX hz using 1
    rw [← hQuotient2 x' hX haBound4, mul_div_assoc]
  obtain ⟨r, w, cf, hCfSpec, hu⟩ := exists_rational_basis_decomposition (Sum.elim c c')
  choose ratEmbed hRatProps using fun q : AlgNumbers => exists_rational_constant_rep o μ q
  have hLinRel : ∀ k, a * ∑ i, ratEmbed (cf (Sum.inr i) k) * bG i - ∑ i, ratEmbed (cf (Sum.inl i) k) * numCoeffs i = 0 := by
    have := eq_zero_of_independent_embedding_sum o μ (Fin r) w (fun k => a * ∑ i, ratEmbed (cf (Sum.inr i) k) * bG i - ∑ i, ratEmbed (cf (Sum.inl i) k) * numCoeffs i)
      hCfSpec ?_
    · exact fun k => congrFun this k
    · simp only [Algebra.smul_def, map_sub, map_mul, map_sum, fun q => (hRatProps q).2, mul_sub, Finset.sum_sub_distrib] at morphism_id ⊢
      have s1 := sum_weighted_sum_swap2 (fun k => algebraMap ℂ μ.M (w k)) (fun i k => algebraMap ℂ μ.M (cf (Sum.inr i) k : ℂ))
        (fun i => fieldEmbedding2 o μ (bG i)) (fieldEmbedding2 o μ a)
      have s2 := sum_weighted_sum_swap2 (fun k => algebraMap ℂ μ.M (w k)) (fun i k => algebraMap ℂ μ.M (cf (Sum.inl i) k : ℂ))
        (fun i => fieldEmbedding2 o μ (numCoeffs i)) 1
      simp only [one_mul] at s2
      rw [s1, s2, sub_eq_zero]
      have hc' : ∀ i, algebraMap ℂ μ.M (c' i) =
          ∑ k, algebraMap ℂ μ.M (cf (Sum.inr i) k : ℂ) * algebraMap ℂ μ.M (w k) := fun i => by
        rw [show c' i = (Sum.elim c c') (Sum.inr i) from rfl, hu (Sum.inr i), map_sum]
        simp only [map_mul]
      have hc : ∀ i, algebraMap ℂ μ.M (c i) =
          ∑ k, algebraMap ℂ μ.M (cf (Sum.inl i) k : ℂ) * algebraMap ℂ μ.M (w k) := fun i => by
        rw [show c i = (Sum.elim c c') (Sum.inl i) from rfl, hu (Sum.inl i), map_sum]
        simp only [map_mul]
      simp only [hc, hc'] at morphism_id
      exact morphism_id
  have hExistsNe2 : ∃ k, ∑ i, (cf (Sum.inr i) k : ℂ) * sectionEval o (G i) (o.pr x) ≠ 0 := by
    by_contra hc
    push Not at hc
    apply gy
    rw [hCoordRep _ hy]
    have e : ∀ i, c' i = ∑ k, (cf (Sum.inr i) k : ℂ) * w k := fun i => hu (Sum.inr i)
    simp only [e, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    calc ∑ i, (cf (Sum.inr i) k : ℂ) * w k * T.ev (o.sec (o.pr x)) (G i)
        = w k * ∑ i, (cf (Sum.inr i) k : ℂ) * sectionEval o (G i) (o.pr x) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [sectionEval]; ring
      _ = 0 := by rw [hc k, mul_zero]
  obtain ⟨k, hk⟩ := hExistsNe2
  have hConstBound : ∀ q : AlgNumbers, T.extendedDegree 0 (algebraMap AlgNumbers T.R q) := fun q s x => by simp
  have hg' : T.extendedDegree j (∑ i, algebraMap AlgNumbers T.R (cf (Sum.inr i) k) * G i) :=
    homogeneous_finset_sum _ fun i => zero_add j ▸ homogeneous_mul2 (hConstBound _) (hG i).1
  have hf' : T.extendedDegree j (∑ i, algebraMap AlgNumbers T.R (cf (Sum.inl i) k) * F i) :=
    homogeneous_finset_sum _ fun i => zero_add j ▸ homogeneous_mul2 (hConstBound _) (hF i).1
  have hEvalAux10 : ∀ {ι' : Type} [Fintype ι'] (q : ι' → AlgNumbers) (H : ι' → T.R) (y' : Vec2 D.n ℝ),
      sectionEval o (∑ i, algebraMap AlgNumbers T.R (q i) * H i) y' = ∑ i, (q i : ℂ) * sectionEval o (H i) y' := by
    intro ι' _ q H y'; simp [sectionEval, map_sum, map_mul]
  have HE : ∀ q, T.φ (ratEmbed q) = T.ι (algebraMap AlgNumbers T.R q) := fun q => by rw [(hRatProps q).1.2.2.2, map_one, div_one]
  have hSumInr : homogeneousFractionRep (∑ i, ratEmbed (cf (Sum.inr i) k) * bG i) j (∑ i, algebraMap AlgNumbers T.R (cf (Sum.inr i) k) * G i) (m.z idx25 ^ j) :=
    ⟨hg', hDataZ, hPowNe7, by simp only [map_sum, map_mul, HE, fun i => (hbG i).2.2.2]; rw [sum_mul_div_eq_div]⟩
  have hSumInl : homogeneousFractionRep (∑ i, ratEmbed (cf (Sum.inl i) k) * numCoeffs i) j (∑ i, algebraMap AlgNumbers T.R (cf (Sum.inl i) k) * F i) (m.z idx25 ^ j) :=
    ⟨hf', hDataZ, hPowNe7, by simp only [map_sum, map_mul, HE, fun i => (hbF i).2.2.2]; rw [sum_mul_div_eq_div]⟩
  have hSubEq3 := sub_eq_zero.1 (hLinRel k)
  have hEvalNeZero : T.ev x (∑ i, algebraMap AlgNumbers T.R (cf (Sum.inr i) k) * G i) ≠ 0 := fun h0 => hk (by
    rw [← hEvalAux10, hs hg', h0, mul_zero])
  have hPhiEq := congrArg T.φ hSubEq3
  rw [map_mul, hSumInl.2.2.2, hSumInr.2.2.2] at hPhiEq
  have hG8 := fractionMap_ne_zero hPowNe7
  have v1 := fieldEmbedding_represents o μ _ hSumInr _ hy hProjNe
  have v2 := fieldEmbedding_represents o μ _ hSumInl _ hy hProjNe
  rw [← hSubEq3, map_mul] at v2
  have v3 := (h.mul hy v1).2.symm.trans v2.2
  rw [hs hg', hs hf', hs hDataZ, mul_div_mul_left _ _ (pow_ne_zero _ s.ne_zero),
    mul_div_mul_left _ _ (pow_ne_zero _ s.ne_zero), ← mul_div_assoc, div_left_inj' (by simpa using hEvPowNe2)] at v3
  refine ⟨j, _, fun g' hMemBot => ?_, _, fun g' hMemBot => ?_, hf', hg', hEvalNeZero, ?_, v3⟩
  · rw [Subgroup.mem_bot] at hMemBot; subst hMemBot; simp
  · rw [Subgroup.mem_bot] at hMemBot; subst hMemBot; simp
  · rw [← mul_div_assoc, div_left_inj' hG8] at hPhiEq
    exact hPhiEq
end

theorem bounded_local_data_of_charts
    (co : ∀ {T : AuxiliaryBounds} {D : Datum2} (o : TorsionExponents T D) (C : D.ThetaFamilyData) (m : T.termModel), Is o 1 C 3 m → ∀ (K : scaleFactor5.LocalAlgebraicChart D) (μ : DifferentialFieldModel K)
      (ψ : T.F →+* μ.M), (∀ x a z, Val ⊥ x a z → ψ a ∈ μ.O (o.pr x) ∧ μ.val (o.pr x) (ψ a) = z) → ∀ n (a : complementDigitSum m n),
        ∃ c : FiniteCoords μ n, (∀ b, ψ (a.t b) = c.t b ∧ ∀ f, ψ (a.d b f) = c.δ b (ψ f)) ∧ ∀ x, a.Support2 x → c.weightedSimplex (o.pr x))
    (cm : ∀ {T : AuxiliaryBounds} {D : Datum2} (o : TorsionExponents T D) (C : D.ThetaFamilyData) (m : T.termModel), Is o 1 C 3 m → ∀ x, D.IsSpecialPoint (o.pr x) → HasBoundedAnnihilatingPolynomial x) :
    BoundedLocalDataPrimes := by
  intro T D o C m hm K μ
  exact ⟨fieldEmbedding2 o μ, ⟨fun x a z => ⟨fun h => hasValueAt_fieldEmbedding_of_val o μ h, fun h => val_of_hasValueAt_embedding o μ hm h⟩,
    fun ι _ z a li h0 => eq_zero_of_independent_embedding_sum o μ ι z a li h0, fun g π hπ => exists_automorph_intertwining_embedding o μ g π hπ,
    fun x a ha hinv => exists_span_denominator_of_invariant o μ hm x a ha hinv, fun n a => co o C m hm K μ _ (fun x a z h => hasValueAt_fieldEmbedding_of_val o μ h) n a,
    fun x h => cm o C m hm x h, mat_mem_level_three_congruence hm⟩⟩

theorem bounded_local_data_primes_of_inputs (wz : LinearGroup.WronskianNonvanishing) (idealUnit : Siegel2.F.GaloisTransitivity) (frameworkInput : F.SpecialPointCountabilityAndDensity) (inertia_of_inputs : F.InertiaFiniteness) : BoundedLocalDataPrimes :=
  bounded_local_data_of_charts (fun _ _ _ hm _ _ _ hCoArg n a => FinitenessStatement.co hm hCoArg discrete_value_height_bounds_holds wz n a)
    (fun _ _ _ hm x h => AnalyticBranchSelection.genericFiberMap idealUnit frameworkInput inertia_of_inputs (by norm_num) (by norm_num) hm x h)

end PureShimura2.matrixSubring2
