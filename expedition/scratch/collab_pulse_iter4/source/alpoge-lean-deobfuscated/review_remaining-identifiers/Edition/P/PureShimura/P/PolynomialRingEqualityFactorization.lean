/- Reading edition
Constructs an equality factorization using polynomials over the growth-function ring,
evaluated along scaled sections. It proves injectivity, homogeneous expansions,
group-action compatibility and separation of congruence subgroups by invariant
polynomials.
-/

import P.PureShimura.I.IntegralClosureFieldConstruction
import P.PureShimura.D.DomainFunctionRingAutomorphicData
import P.PureShimura.P.PrimePowerLevelAndFrobeniusAssembly

set_option autoImplicit false

noncomputable section
namespace PureShimura2.Lattice3.AdmissibleData3
open Polynomial PureShimura2.MatrixGroup PureShimura2.MatrixGroup.AuxiliaryBounds PureShimura2.FrobeniusNorm PureShimura2.EntrywiseAnalyticAt.P
open normProduct (translateWitt ratMatrixToComplex queryKey)
open G (restrictedFunctionAlgebra mk guardedPhi mem_span_image2 extend_apply_of_mem)

variable {T : AuxiliaryBounds} {D : Datum2} (o : TorsionExponents T D) (m : T.termModel) {F F' : T.X → ℂ} {j : ℕ} {y : Vec2 D.n ℝ}

theorem tagCoordMap {f : ℕ → Vec2 D.n ℝ → ℂ} (h : ∀ i, f i ∈ D.polynomialGrowthFunctions) (s : Finset ℕ) :
    ∃ (C : ℝ) (k : ℕ), ∀ y ∈ D.X, ∑ i ∈ s, ‖f i y‖ + 1 ≤ C * (1 + ‖y‖) ^ k := by
  choose C k b using fun i => (h i).2
  refine ⟨∑ i ∈ s, |C i| + 1, ∑ i ∈ s, k i, fun y hy => ?_⟩
  rw [add_mul, one_mul, Finset.sum_mul]
  exact add_le_add (Finset.sum_le_sum fun i hi => (b i y hy).trans (mul_le_mul (le_abs_self _) (pow_le_pow_right₀ (EntrywiseAnalyticAt.P.one_le_one_add_norm3 y)
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi)) (by positivity) (abs_nonneg _))) (one_le_pow₀ (EntrywiseAnalyticAt.P.one_le_one_add_norm3 y))

theorem pr_mem_domain (x : T.X) : o.pr x ∈ D.X :=
  o.im.1.le ⟨x, rfl⟩

theorem exists_scaled_trace_projection (x : T.X) : ∃ s : ℂˣ, x = s • o.sec (o.pr x) :=
  (o.im.2 _ _).1 (o.sc _ (pr_mem_domain o x)).1

theorem homogeneous_eq_of_eq_on_sections (a : harm j F) (b : harm j F') (e : ∀ y ∈ D.X, F (o.sec y) = F' (o.sec y)) (x : T.X) : F x = F' x := by
  obtain ⟨s, k⟩ := exists_scaled_trace_projection o x
  rw [k, a, b, e _ (pr_mem_domain o x)]

theorem homogeneous_comp_smul (a : harm j F) (g : T.G) : harm j fun x => F (g • x) := fun s x => by
  simp only [T.stabilizer_proj_eq_of_cond_indep]; exact a s _

theorem hom_mat (g : T.G) : D.Hom D (o.mat g) :=
  ((o.inj.2 _).1 ⟨g, rfl⟩).elim fun _ h => h.2.1

theorem extendedGroupLaw (a : harm j F) (g : T.G) (h : y ∈ D.X) : D.idx5 (ratMatrixToComplex (o.mat g)) y ^ (T.k * j) ≠ 0 ∧
    F (o.sec (translateWitt (o.mat g) y)) = D.idx5 (ratMatrixToComplex (o.mat g)) y ^ (T.k * j) * F (g • o.sec y) := by
  obtain ⟨s, e, k⟩ := (o.sc y h).2 g
  rw [e, a, pow_mul, ← k]
  exact ⟨pow_ne_zero _ s.ne_zero, rfl⟩

theorem complex_and_translate_of_mat_eq {γ : IntGL D.n} {g : T.G} (e : o.mat g = queryKey γ.1) : ratMatrixToComplex (o.mat g) = EntrywiseAnalyticAt.domainActionMatrix D γ ∧ ∀ y, translateWitt (o.mat g) y = act2 γ y :=
  e ▸ ⟨Matrix.ext fun _ _ => Rat.cast_intCast _, congrFun (PrimeFiltrationFamily.realMatrix_evalPolynomial_eq_cast γ)⟩

def hEq9 (x : T.X) : (restrictedFunctionAlgebra D)[X] →ₐ[ℂ] ℂ := aevalTower (G.ev ⟨_, pr_mem_domain o x⟩) (exists_scaled_trace_projection o x).choose.1
include m

theorem sectionPolyEval_smul_sec (s : ℂˣ) (h : y ∈ D.X) (P : (restrictedFunctionAlgebra D)[X]) : hEq9 o (s • o.sec y) P = P.eval₂ (G.ev ⟨y, h⟩ : restrictedFunctionAlgebra D →+* ℂ) s.1 := by
  have e : o.pr (s • o.sec y) = y := ((o.im.2 _ _).2 ⟨s, rfl⟩).symm.trans (o.sc y h).1
  obtain ⟨I, n, -⟩ := m.theta_tangent_eq_zero_of_proportional (o.sec y)
  have k := congrArg (T.ev · (m.z (I 0))) ((exists_scaled_trace_projection o (s • o.sec y)).choose_spec.trans (congrArg (_ • o.sec ·) e))
  exact congrArg₂ (fun (a : D.X) b => P.eval₂ (G.ev a : restrictedFunctionAlgebra D →+* ℂ) b) (Subtype.ext e) (mul_right_cancel₀
    (left_ne_zero_of_mul ((map_mul _ _ _).symm.trans_ne n)) (by simpa only [m.hOneLeZ2 (I 0) _ (o.sec y), pow_one] using k.symm))

theorem homogeneous_monomial_eval (a : restrictedFunctionAlgebra D) : harm j (hEq9 o · (monomial j a)) ∧ ∀ y (h : y ∈ D.X), hEq9 o (o.sec y) (monomial j a) = a.1 ⟨y, h⟩ := by
  refine ⟨fun s x => ?_, fun y h => ?_⟩
  · obtain ⟨t, k⟩ := exists_scaled_trace_projection o x
    rw [k, smul_smul]
    simp only [sectionPolyEval_smul_sec o m _ (pr_mem_domain o x), eval₂_monomial, Units.val_mul]
    ring
  · have := sectionPolyEval_smul_sec o m 1 h (monomial j a)
    rwa [one_smul, eval₂_monomial, Units.val_one, one_pow, mul_one] at this

theorem mono (a : harm j F) (b : (fun y => F (o.sec y)) ∈ D.polynomialGrowthFunctions) : ∃ P, ∀ x, hEq9 o x P = F x :=
  ⟨_, homogeneous_eq_of_eq_on_sections o (homogeneous_monomial_eval o m (mk b)).1 a (homogeneous_monomial_eval o m (mk b)).2⟩

theorem sectionPolyEval_growth (P : (restrictedFunctionAlgebra D)[X]) : (fun y => hEq9 o (o.sec y) P) ∈ D.polynomialGrowthFunctions :=
  mem_polynomialGrowth_of_eqOn (mem_span_image2 (P.eval 1)) fun y h => by
    have := sectionPolyEval_smul_sec o m 1 h P
    rw [one_smul, Units.val_one, eval₂_at_one] at this
    exact this.trans (extend_apply_of_mem _ h).symm

theorem sectionPolyEval_injective (P Q : (restrictedFunctionAlgebra D)[X]) (e : ∀ x, hEq9 o x P = hEq9 o x Q) : P = Q :=
  Polynomial.ext fun n => Subtype.ext (funext fun y => by
    have := eq_of_infinite_eval_eq (P.map (G.ev y : restrictedFunctionAlgebra D →+* ℂ)) (Q.map _) ((Set.finite_singleton 0).infinite_compl.mono
      fun s (z : s ≠ 0) => (eval_map _ _).trans (((sectionPolyEval_smul_sec o m (.mk0 s z) y.2 P).symm.trans ((e _).trans
        (sectionPolyEval_smul_sec o m (.mk0 s z) y.2 Q))).trans (eval_map _ _).symm))
    exact (coeff_map _ n).symm.trans ((congrArg (coeff · n) this).trans (coeff_map _ n)))

theorem exists_hEq_ev (f : T.R) : ∃ P, ∀ x, hEq9 o x P = T.ev x f := by
  obtain ⟨N, g, a, rfl⟩ := T.inducedMap f
  choose P e using fun j => (T.exists_finite_valuation_conditions (g j)).elim fun A k => ((o.op A).1 k.1).elim fun M t => mono o m (a j)
    ((o.coordForm M j (fun y => T.ev (o.sec y) (g j)) t.1).2 ⟨1, 1, fun _ => g j, fun _ => ⟨a j, fun b γ u v => k.2 b (t.2 b γ u v)⟩,
      fun y _ => by simp⟩).1
  exact ⟨∑ j ∈ Finset.range N, P j, fun x => by simp [e]⟩

variable (Y : G.PointCountHypotheses) {C : D.ThetaFamilyData} {M : ℕ} (p : 0 < M) (i : Is o 1 C M m)
include Y in
theorem sigma_equivariant (g : T.G) (P : (restrictedFunctionAlgebra D)[X]) : ∃ Q, ∀ x, hEq9 o x Q = hEq9 o (g⁻¹ • x) P := by
  obtain ⟨c, -⟩ := Y.height_bound_of_offdiag D
  induction P using Polynomial.induction_on' with
  | add _ _ a b => exact ⟨a.choose + b.choose, fun x => by rw [map_add, map_add, a.choose_spec, b.choose_spec]⟩
  | monomial j a =>
    refine mono o m (homogeneous_comp_smul (homogeneous_monomial_eval o m a).1 g⁻¹) (mem_polynomialGrowth_of_eqOn (G.growth_comp_hom c c Y.hc Y.ce (hom_mat o g⁻¹) (mul_mem (S := Subalgebra ℂ _)
      (s := relMatrix D) (pow_mem (matrixPointMap_mem_polyGrowth Y.cn (ratMatrixToComplex (o.mat g))) (T.k * j)) (sectionPolyEval_growth o m (monomial j a)))) fun y h => ?_)
    have := (extendedGroupLaw o (homogeneous_comp_smul (homogeneous_monomial_eval o m (j := j) a).1 g⁻¹) g (y := translateWitt (o.mat g⁻¹) y) ((hom_mat o g⁻¹).2 y h)).2
    rw [← G.translateWitt_mul, ← map_mul, mul_inv_cancel, map_one, G.rational_action_one] at this
    simp only [inv_smul_smul] at this
    exact this

include i

theorem mem_gamma_iff_congruence2 (g : T.G) : g ∈ m.Γ ↔ ∃ γ ∈ D.level2 M, o.mat g = queryKey γ.1 := by
  simpa only [Matrix.one_mul, Matrix.mul_one] using i.level2 g

include p in
theorem exists_ev_expansion_of_invariant (a : harm j F) (b : (fun y => F (o.sec y)) ∈ D.polynomialGrowthFunctions) (k : ∀ g ∈ m.Γ, ∀ x, F (g • x) = F x) :
    ∃ (l : ℕ) (c : Fin l → ℂ) (b : Fin l → T.R), ∀ x, F x = ∑ i, c i * T.ev x (b i) := by
  obtain ⟨l, c, g, g1, g2⟩ := (o.coordForm M j _ p).1 ⟨b, fun γ u y h => by
    obtain ⟨g, e⟩ := (o.inj.2 (queryKey γ.1)).2 (G.scaledDerivative.height_properties_of_number_field_eq (β := queryKey γ⁻¹.1) ⟨(G.equivariant_of_mem_congruence3 u).2.2, (G.equivariant_of_mem_congruence3 (inv_mem u)).2.2,
      by rw [← G.intMatrixToRat_mul, inv_mul_cancel]; exact L.cast_integral_matrix_one, by rw [← G.intMatrixToRat_mul, mul_inv_cancel]; exact L.cast_integral_matrix_one⟩)
    have := (extendedGroupLaw o a g h).2
    rwa [(complex_and_translate_of_mat_eq o e).1, (complex_and_translate_of_mat_eq o e).2, k g ((mem_gamma_iff_congruence2 o m i g).2 ⟨γ, u, e⟩)] at this⟩
  exact ⟨l, c, g, homogeneous_eq_of_eq_on_sections o a (fun s x => by simp only [fun i => (g1 i).1 s x, Finset.mul_sum, mul_left_comm]) g2⟩

include Y in
theorem hOrderAux {A : Subgroup T.G} (l : A ≤ m.Γ) (x : T.X) {g : T.G} (u : g ∈ m.Γ) (n : g ∉ A) :
    ∃ P, (∀ a ∈ A, ∀ y, hEq9 o (a • y) P = hEq9 o y P) ∧ hEq9 o (g • x) P ≠ hEq9 o x P := by
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : Subgroup (IntGL D.n), ∀ γ, γ ∈ Λ ↔ γ ∈ D.level2 M ∧ ∃ a ∈ A, o.mat a = queryKey γ.1 :=
    ⟨D.level2 M ⊓ (A.map o.mat.toHomUnits).comap (Units.map (Int.castRingHom ℚ).mapMatrix.toMonoidHom), fun γ =>
      and_congr_right' (exists_congr fun a => and_congr_right' Units.ext_iff)⟩
  obtain ⟨b, -, s⟩ := Y.hOrderAux D Λ fun γ h => LinearGroup.roundedWeight_le_scaled (one_dvd M) ((hΛ γ).1 h).1
  obtain ⟨f, q, f1, hFSpec⟩ := s _ (pr_mem_domain o (g • x)) {o.pr x} (Set.singleton_subset_iff.2 (pr_mem_domain o x)) (Set.finite_singleton _) (by
    rintro ⟨γ, h, _, rfl, e⟩
    obtain ⟨-, a, v, w⟩ := (hΛ γ).1 h
    obtain ⟨t, k⟩ := (o.im.2 _ _).1 (e.trans (((complex_and_translate_of_mat_eq o w).2 _).symm.trans (o.eqv a x).symm))
    exact n (inv_mul_eq_one.1 (m.free _ (mul_mem (inv_mem u) (l v)) x t (by rw [mul_smul, k, T.stabilizer_proj_eq_of_cond_indep, inv_smul_smul])) ▸ v))
  obtain ⟨w, -, r, -⟩ := id q
  obtain ⟨e1, e2⟩ := homogeneous_monomial_eval o m (j := w) (mk (b q) ^ T.k)
  replace e2 : ∀ y ∈ D.X, hEq9 o (o.sec y) (monomial w (mk (b q) ^ T.k)) = f y ^ T.k := e2
  have v : ∀ x, hEq9 o x (monomial w (mk (b q) ^ T.k)) = 0 ↔ f (o.pr x) = 0 := fun x => by
    obtain ⟨t, k⟩ := exists_scaled_trace_projection o x
    rw [show hEq9 o x _ = t.1 ^ w * f (o.pr x) ^ T.k from
      ((congrArg (hEq9 o · _) k).trans (e1 t _)).trans (congrArg _ (e2 _ (pr_mem_domain o x)))]
    simp [T.kpos.ne']
  refine ⟨_, fun a h => homogeneous_eq_of_eq_on_sections o (homogeneous_comp_smul e1 a) e1 fun y t => ?_, fun z => f1 ((v _).1 (z.trans ((v x).2 (hFSpec _ rfl))))⟩
  obtain ⟨γ, c, e⟩ := (mem_gamma_iff_congruence2 o m i a).1 (l h)
  obtain ⟨z, k⟩ := extendedGroupLaw o e1 a t
  refine mul_left_cancel₀ z (k.symm.trans ?_)
  rw [e2 (translateWitt (o.mat a) y) ((hom_mat o a).2 y t), e2 y t, (complex_and_translate_of_mat_eq o e).1, (complex_and_translate_of_mat_eq o e).2, r γ ((hΛ γ).2 ⟨c, a, h, e⟩) y t]
  ring

def polyEqualityFactorization (integralInput2 : analyticDivisionProperty) : HasEqualityFactorization m where
  H := (restrictedFunctionAlgebra D)[X]
  dom := have := G.hermitianDomain2 Y (D := D); inferInstance
  norm2 := have := G.hermitianDomain2 Y (D := D); have := G.norm2 (Y.height_bound_of_offdiag D).choose Y integralInput2; inferInstance
  ev := hEq9 o
  inj := sectionPolyEval_injective o m
  inducedMap P := ⟨_, _, fun j => (homogeneous_monomial_eval o m (P.coeff j)).1, P.as_sum_range⟩
  inc := exists_hEq_ev o m
  sigma_equivariant := sigma_equivariant o m Y
  full _ P a := exists_ev_expansion_of_invariant o m p i a (sectionPolyEval_growth o m P)
  hOrderAux _ l x _ := hOrderAux o m Y i l x

omit o m p i in
theorem equality_factorization_exists (Y : G.PointCountHypotheses) (integralInput2 : analyticDivisionProperty) : ExistsExtensionHolomorphicIntegral := fun D C M T o m p _ i => by
  obtain ⟨h, e1, e2⟩ : ∃ h : HasEqualityFactorization m, (∀ P, (fun y => h.ev (o.sec y) P) ∈ D.polynomialGrowthFunctions) ∧
      ∀ j F, harm j F → (fun y => F (o.sec y)) ∈ D.polynomialGrowthFunctions → ∃ P, ∀ x, h.ev x P = F x :=
    ⟨polyEqualityFactorization o m Y p i integralInput2, sectionPolyEval_growth o m, fun _ _ => mono o m⟩
  refine ⟨h.slotDegree, h.hFinMod, h.ext, h.evaluation_eq_and_mem_of_height_bounds o.can.1, fun j F a => ⟨fun ⟨f, e⟩ => ⟨(mem_polynomialGrowth_of_eqOn (e1 f.1) fun y _ => (e _).symm).1,
    _, monic_X_sub_C f, fun y => by simp [e]⟩, fun ⟨b, P, p1, p2⟩ => ?_⟩⟩
  obtain ⟨c, k, g⟩ := tagCoordMap (fun l => e1 (P.coeff l).1) (Finset.range P.natDegree)
  obtain ⟨Q, q⟩ := e2 j F a ⟨b, c, k, fun y t => by
    have := G.exists_root_of_pow_eq (p1.map (h.slotDegree.ev (o.sec y) : h.slotDegree.R →+* ℂ)) (a := F (o.sec y)) (b := 1)
      (by rw [scaleRoots_one, eval_map]; exact p2 _)
    rw [p1.natDegree_map, norm_one, mul_one, Finset.sum_congr rfl fun l _ => congrArg norm (coeff_map _ l)] at this
    exact this.trans (g y t)⟩
  exact ⟨⟨Q, isIntegral_trans (A := h.integralClosureRing) _ ⟨P, p1, h.inj _ _ fun x => (hom_eval₂ (R := h.integralClosureRing) P _ (h.ev x : h.H →+* ℂ) Q).trans
    (((congrArg (P.eval₂ _) (q x)).trans (p2 x)).trans (map_zero _).symm)⟩⟩, q⟩

end PureShimura2.Lattice3.AdmissibleData3
