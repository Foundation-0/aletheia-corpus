/- Reading edition
Constructs an étale algebra representing normalized Lie frame equations and proves lifting
results for compatible frames over valuation rings and Frobenius fixed points.
-/

import P.PureShimura.U.UniversalFrameRingSmoothness
import P.PureShimura.F.FrameMatricesUnderBaseChange
import P.PureShimura.D.DerivationsOfMatricesAndFrameTransport
import P.PureShimura.R.ReducednessOfSmoothAlgebras
import P.PureShimura.E.EtaleNeighborhoodsOfFrobeniusPoints
import P.PureShimura.F.FrobeniusLiftsAndTeichmullerRigidity

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace PureShimuraBounds2.C.BoxRow
open Matrix MvPolynomial PureShimura2 PureShimura2.matrixSubring2 PureShimura2.matrixSubring2.P PureShimura2.L
open normProduct (GradedPairingData)
open Ideal.Quotient (mk mk_surjective)
variable {s : GradedPairingData} {B B₁ U U' : Type} [CommRing B] [CommRing B₁] [CommRing U] [CommRing U'] (P : isChartPlace B s.N s.m) (m : ℕ)
  (J : Fin s.N → Fin s.N × Fin s.N)

def normalizationMatrix (g : SquareMatrix s.N U) : SquareMatrix s.N U :=
  of fun b c => if s.w b = 1 then ∑ k, (s.L.c c (J b).1 k : U) * g k (J b).2 else if b = c then 1 else 0
def frameDeterminantProduct (g : SquareMatrix s.N U) : U := m * (2 * (killingMatrix2 s.L U).det) * (g.det * (normalizationMatrix J g).det)
abbrev FrameVariable (s : GradedPairingData) := Option (Fin s.N × Fin s.N)
abbrev LayeredIndex (s : GradedPairingData) := Option (Fin s.N ⊕ Option (Fin s.N) × Fin s.N × Fin s.N)
def hgZero2 (y : FrameVariable s → U) : SquareMatrix s.N U := of fun i j => y (some (i, j))
def frameEquations (φ : B →+* U) (n : Fin s.N → U) (y : FrameVariable s → U) : LayeredIndex s → U
  | none => y none * frameDeterminantProduct m J (hgZero2 y) - 1
  | some (.inl b) => if s.w b = 1 then y (some (J b)) - n b else 0
  | some (.inr (none, p)) => (hgZero2 y * P.ad φ (φ ∘ P.h) - intervalGrading s U * hgZero2 y) p.1 p.2
  | some (.inr (some i, p)) => (hgZero2 y * (P.c i).map φ - ad s.L U (fun a => hgZero2 y a i) * hgZero2 y) p.1 p.2
def CellAssignment (φ : B →+* U) (n : Fin s.N → U) (g : SquareMatrix s.N U) : Prop :=
  IsCompatibleGauge P φ g ∧ (∀ b, s.w b = 1 → g (J b).1 (J b).2 = n b) ∧ IsUnit (frameDeterminantProduct m J g)
theorem ad_mul_entry (g : SquareMatrix s.N U) (a : Vec2 s.N U) (i j) : (ad s.L U a * g) i j = ∑ c, (∑ k, (s.L.c c i k : U) * g k j) * a c := by
  rw [ad, Matrix.sum_mul, Matrix.sum_apply]
  exact Finset.sum_congr rfl fun c _ => by rw [smul_mul_assoc, mul_comm]; rfl
theorem normalization_matrix_mul_vec (g : SquareMatrix s.N U) (a : Vec2 s.N U) (b) :
    (normalizationMatrix J g *ᵥ a) b = if s.w b = 1 then (ad s.L U a * g) (J b).1 (J b).2 else a b := by
  split_ifs with h <;> simp [normalizationMatrix, h, mulVec, dotProduct, ad_mul_entry]
theorem map_det_killing_matrix (L : LieLattice2 s.N) (ψ : U →+* U') : ψ (killingMatrix2 L U).det = (killingMatrix2 L U').det := (ψ.map_det _).trans (congrArg det (by ext; simp [killingMatrix2]))
theorem map_frame_determinant_product (ψ : U →+* U') (g : SquareMatrix s.N U) : ψ (frameDeterminantProduct m J g) = frameDeterminantProduct m J (g.map ψ) := by
  have a : ψ.mapMatrix (killingMatrix2 s.L U) = killingMatrix2 s.L U' := by ext; simp [killingMatrix2]
  have b : ψ.mapMatrix (normalizationMatrix J g) = normalizationMatrix J (g.map ψ) := by ext; simp [normalizationMatrix, apply_ite ψ]
  simp only [frameDeterminantProduct, map_mul, map_natCast, map_ofNat, RingHom.map_det, a, b]
  rfl
variable {P m J} {φ : B →+* U} {n : Fin s.N → U} {y y' : FrameVariable s → U} {g g' : SquareMatrix s.N U}
theorem map_frame_equations (ψ : U →+* U') (i) : ψ (frameEquations P m J φ n y i) = frameEquations P m J (ψ.comp φ) (ψ ∘ n) (ψ ∘ y) i := by
  rcases i with _ | b | ⟨_ | i, p⟩
  · simp only [frameEquations, map_sub, map_mul, map_one, map_frame_determinant_product]; rfl
  · simp [frameEquations, apply_ite ψ]
  · refine congrFun₂ (show (_ - _ : SquareMatrix s.N U).map ψ = _ - _ by
      rw [Matrix.map_sub _ (map_sub ψ), Matrix.map_mul, Matrix.map_mul, ad_map_comp2, grading_map]; rfl) p.1 p.2
  · refine congrFun₂ (show (_ - _ : SquareMatrix s.N U).map ψ = _ - _ by
      rw [Matrix.map_sub _ (map_sub ψ), Matrix.map_mul, Matrix.map_mul, ad_map_ringHom]; rfl) p.1 p.2
theorem map_frame_solution (h : frameEquations P m J φ n y = 0) (ψ : U →+* U') : frameEquations P m J (ψ.comp φ) (ψ ∘ n) (ψ ∘ y) = 0 :=
  funext fun i => (map_frame_equations ψ i).symm.trans ((congrArg ψ (congrFun h i)).trans (map_zero ψ))
theorem units_of_frame_determinant_product (h : IsUnit (frameDeterminantProduct m J g)) : IsUnit (m : U) ∧ UniformResiduesBelowDepth s U ∧ IsUnit g.det ∧ IsUnit (normalizationMatrix J g).det := by
  simpa only [frameDeterminantProduct, UniformResiduesBelowDepth, IsUnit.mul_iff, and_assoc] using h
theorem signMatrix (h : frameEquations P m J φ n y = 0) : CellAssignment P m J φ n (hgZero2 y) :=
  have u : IsUnit (frameDeterminantProduct m J (hgZero2 y)) := .of_mul_eq_one_right _ (sub_eq_zero.1 (congrFun h none))
  ⟨frameCondition_of_basis ((isUnit_iff_isUnit_det _).2 (units_of_frame_determinant_product u).2.2.1)
    (fun i => sub_eq_zero.1 (Matrix.ext fun a b => congrFun h (some (.inr (some i, a, b)))))
    (sub_eq_zero.1 (Matrix.ext fun a b => congrFun h (some (.inr (none, a, b))))),
    fun b e => sub_eq_zero.1 ((if_pos e).symm.trans (congrFun h (some (.inl b)))), u⟩
theorem CellAssignment.ex (h : CellAssignment P m J φ n g) : ∃ y, hgZero2 y = g ∧ frameEquations P m J φ n y = 0 := by
  obtain ⟨u, e⟩ := h.2.2.exists_left_inv
  refine ⟨(·.elim u fun p => g p.1 p.2), rfl, funext fun i => ?_⟩
  rcases i with _ | b | ⟨_ | i, p⟩
  · exact sub_eq_zero.2 e
  · exact ite_eq_right_iff.2 fun o => sub_eq_zero.2 (h.2.1 b o)
  · exact congrFun₂ (sub_eq_zero.2 h.1.2.2) p.1 p.2
  · exact congrFun₂ (sub_eq_zero.2 (frameCondition_basis_eq h.1 i)) p.1 p.2
theorem frame_solution_ext (h : frameEquations P m J φ n y = 0) (h' : frameEquations P m J φ n y' = 0) (e : hgZero2 y = hgZero2 y') : y = y' := funext fun j => by
  rcases j with _ | p
  · exact (signMatrix h').2.2.mul_right_cancel ((e ▸ sub_eq_zero.1 (congrFun h none)).trans (sub_eq_zero.1 (congrFun h' none)).symm)
  · exact congrFun₂ e p.1 p.2
theorem weight_sub_one_sq_of_ne_one {b : Fin s.N} (h : s.w b ≠ 1) : (((s.w b : ℕ) : U) - 1) * (((s.w b : ℕ) : U) - 1) = 1 := by
  generalize s.w b = k at h
  fin_cases k
  · simp
  · exact absurd rfl h
  · norm_num
section
variable {I : Ideal U} (hI : I * I = ⊥)
local notation "q" => RingHom.mapMatrix (mk I)
theorem mul_vec_mem_ideal_of_terms {M : SquareMatrix s.N U} {x : Vec2 s.N U} {i} (h : ∀ j, M i j * x j ∈ I) : (M *ᵥ x) i ∈ I :=
  show ∑ j, M i j * x j ∈ I from I.sum_mem fun j _ => h j
theorem quotient_ad_eq_zero {a : Vec2 s.N U} (h : ∀ i, a i ∈ I) : q (ad s.L U a) = 0 := (ad_map_ringHom _ a).trans (by
  rw [show mk I ∘ a = 0 from funext fun i => Ideal.Quotient.eq_zero_iff_mem.2 (h i)]; exact (adLinear _ _).map_zero)
include hI
theorem eq_of_congruent_lifts (h : CellAssignment P m J φ n g) (h' : CellAssignment P m J φ n g') (e : q g = q g') : g = g' := by
  obtain ⟨-, ⟨-, k⟩, u, v⟩ := units_of_frame_determinant_product h'.2.2
  obtain ⟨-, a1, a2⟩ := frame_quotient_centralizes h.1 h'.1
  have a3 := nonsing_inv_mul_cancel_right g' g u
  have hQuotientOne : q (g * g'⁻¹) = 1 := by rw [map_mul, e, ← map_mul, mul_nonsing_inv _ u, map_one]
  obtain ⟨D, hD⟩ : ∃ D, g * g'⁻¹ = 1 + D := ⟨_, (add_sub_cancel _ _).symm⟩
  rw [hD] at a1 a2 a3 hQuotientOne
  rw [map_add, map_one, add_eq_left] at hQuotientOne
  obtain ⟨a, rfl⟩ := tripleUltrafilter k (δ := D) fun x => by
    have := a1 x
    rw [add_mulVec, one_mulVec, ad_add, add_mul, add_mul, mul_add, mul_add, mul_eq_zero_of_map_zero hI (quotient_ad_eq_zero (a := D *ᵥ x) fun i => mul_vec_mem_ideal_of_terms fun j =>
      I.mul_mem_right _ (map_eq_zero_iff2.1 hQuotientOne i j)) hQuotientOne] at this
    linear_combination (norm := noncomm_ring) -this
  have hMulVecZero : intervalGrading s U *ᵥ a = 0 := ad_injective2 k ((ad_grading_mulVec_commutator s a).trans (Eq.trans (by linear_combination (norm := noncomm_ring) -a2)
    (adLinear _ _).map_zero.symm))
  have : a = 0 := mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 v) (funext fun b => by
    rw [mulVec_zero, normalization_matrix_mul_vec]
    split_ifs with o
    · have := congrFun₂ a3 (J b).1 (J b).2
      rwa [add_mul, one_mul, Matrix.add_apply, h.2.1 b o, h'.2.1 b o, add_eq_left] at this
    · rw [← one_mul (a b), ← weight_sub_one_sq_of_ne_one o, mul_assoc, show _ * a b = 0 from (mulVec_diagonal _ _ _).symm.trans (congrFun hMulVecZero b), mul_zero]
      rfl)
  rw [← a3, this, ad_eq_ad_linear, map_zero, add_zero, one_mul]
theorem exists_int_lift_of_reduction (ok : P.withinBounds) {G : SquareMatrix s.N (U ⧸ I)} (h : CellAssignment P m J ((mk I).comp φ) (mk I ∘ n) G) : ∃ g, CellAssignment P m J φ n g ∧ q g = G := by
  have un {g : SquareMatrix s.N U} (e : q g = G) : IsUnit (frameDeterminantProduct m J g) := isUnit_of_isUnit_mod_square_zero I ((sq I).trans hI) _ (by
    rw [map_frame_determinant_product]; exact (show g.map (mk I) = G from e) ▸ h.2.2)
  choose g₀ e using fun i j => mk_surjective (G i j)
  obtain rfl : (of g₀).map (mk I) = G := Matrix.ext e
  obtain ⟨g, gi, c⟩ := square_zero_frame_lifting_holds s B U P φ ok (units_of_frame_determinant_product (un (g := of g₀) rfl)).2.1 I _ hI h.1
  have c := sub_eq_zero.1 ((map_sub q _ _).symm.trans (map_eq_zero_iff2.2 c))
  obtain ⟨a, ha, hb⟩ : ∃ a, (∀ i, a i ∈ I) ∧ normalizationMatrix J g *ᵥ a = fun b => if s.w b = 1 then n b - g (J b).1 (J b).2 else 0 :=
    ⟨(normalizationMatrix J g)⁻¹ *ᵥ fun b => if s.w b = 1 then n b - g (J b).1 (J b).2 else 0, fun i => mul_vec_mem_ideal_of_terms fun b => I.mul_mem_left _ (by
      split_ifs with o
      exacts [Ideal.Quotient.eq.1 ((h.2.1 b o).symm.trans (congrFun₂ c _ _).symm), zero_mem _]),
      by rw [mulVec_mulVec, mul_nonsing_inv _ (units_of_frame_determinant_product (un c)).2.2.2, one_mulVec]⟩
  have hb b := (normalization_matrix_mul_vec J g a b).symm.trans (congrFun hb b)
  have d := quotient_ad_eq_zero ha
  have o : q (1 + ad s.L U a) = 1 := by rw [map_add, d, add_zero, map_one]
  have c' : q ((1 + ad s.L U a) * g) = (of g₀).map (mk I) := by rw [map_mul, o, one_mul]; exact c
  refine ⟨_, ⟨normalizingFrame_mul_left gi ⟨isUnit_of_map hI (o ▸ isUnit_one), fun x => ?_, ?_⟩, fun b e => ?_, un c'⟩, c'⟩
  · have e1 := mul_eq_zero_of_map_zero hI (show q (ad s.L U a * ad s.L U x - ad s.L U x * ad s.L U a) = 0 by simp only [map_sub, map_mul, d]; simp) d
    rw [add_mulVec, one_mulVec, ad_add, ad_bracket_eq_commutator]
    linear_combination (norm := noncomm_ring) -e1
  · have e1 := ad_grading_mulVec_commutator s a
    rw [show intervalGrading s U *ᵥ a = 0 from funext fun b => (mulVec_diagonal _ _ _).trans (by
      by_cases e : s.w b = 1
      · simp [e]
      · simp [show a b = 0 by simpa only [if_neg e] using hb b]), ad_eq_ad_linear, map_zero] at e1
    linear_combination (norm := noncomm_ring) e1
  · have := hb b
    rw [if_pos e, if_pos e] at this
    rw [add_mul, one_mul, Matrix.add_apply, this, add_sub_cancel]
end
section
variable (P m J) (φ : B →+* B₁) (n : Fin s.N → B₁)
abbrev FrameSolutionRing := MvPolynomial (FrameVariable s) B₁ ⧸ Ideal.span (Set.range (frameEquations P m J ((C : B₁ →+* MvPolynomial (FrameVariable s) B₁).comp φ) (C ∘ n) X))
def frameCoordinate (j : FrameVariable s) : FrameSolutionRing P m J φ n := mk _ (X j)
def hShiftIndep3 : B₁ →+* FrameSolutionRing P m J φ n := algebraMap _ _
theorem universal_frame_equations : frameEquations P m J ((hShiftIndep3 P m J φ n).comp φ) (hShiftIndep3 P m J φ n ∘ n) (frameCoordinate P m J φ n) = 0 := funext fun i =>
  (map_frame_equations (φ := C.comp φ) (n := C ∘ n) (y := X) (mk _) i).symm.trans (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨i, rfl⟩))
variable {P m J φ n}
theorem univ2 (c : B₁ →+* U) (h : frameEquations P m J (c.comp φ) (c ∘ n) y = 0) :
    ∃ θ : FrameSolutionRing P m J φ n →+* U, θ.comp (hShiftIndep3 P m J φ n) = c ∧ θ ∘ frameCoordinate P m J φ n = y := by
  have a : (eval₂Hom c y).comp C = c := RingHom.ext (eval₂Hom_C c y)
  have b : eval₂Hom c y ∘ X = y := funext (eval₂Hom_X' c y)
  exact ⟨Ideal.Quotient.lift _ (eval₂Hom c y) (Ideal.span_le (I := RingHom.ker _) |>.2 (Set.range_subset_iff.2 fun i =>
    (map_frame_equations _ i).trans (by rw [← RingHom.comp_assoc, ← Function.comp_assoc, ← RingHom.coe_comp, a, b, h]; rfl))), a, b⟩
theorem frame_solution_ring_hom_ext {θ θ' : FrameSolutionRing P m J φ n →+* U} (a : θ.comp (hShiftIndep3 P m J φ n) = θ'.comp (hShiftIndep3 P m J φ n))
    (b : θ ∘ frameCoordinate P m J φ n = θ' ∘ frameCoordinate P m J φ n) : θ = θ' :=
  Ideal.Quotient.ringHom_ext (ringHom_ext (RingHom.congr_fun a) (congrFun b))
theorem frame_equations_of_ring_hom (θ : FrameSolutionRing P m J φ n →+* U) {c : B₁ →+* U} (e : θ.comp (hShiftIndep3 P m J φ n) = c) :
    frameEquations P m J (c.comp φ) (c ∘ n) (θ ∘ frameCoordinate P m J φ n) = 0 := e ▸ map_frame_solution (universal_frame_equations P m J φ n) θ
variable (m J φ n) in
theorem frame_structure_map_etale (ok : P.withinBounds) : (hShiftIndep3 P m J φ n).Etale := RingHom.etale_algebraMap.2 ⟨Algebra.FormallyEtale.iff_comp_bijective.2
    fun U _ _ I hI => ⟨fun θ θ' e => ?_, fun θ => ?_⟩, .quotient (Submodule.fg_span (Set.finite_range _))⟩
where finally
  · have a := frame_equations_of_ring_hom θ.toRingHom θ.comp_algebraMap
    have b := frame_equations_of_ring_hom θ'.toRingHom θ'.comp_algebraMap
    exact AlgHom.coe_ringHom_injective (frame_solution_ring_hom_ext (θ.comp_algebraMap.trans θ'.comp_algebraMap.symm)
      (frame_solution_ext a b (eq_of_congruent_lifts ((sq I).symm.trans hI) (signMatrix a) (signMatrix b) (Matrix.ext fun i j => AlgHom.congr_fun e _))))
  · have a := frame_equations_of_ring_hom θ.toRingHom (c := (mk I).comp (algebraMap B₁ U)) θ.comp_algebraMap
    obtain ⟨g, h', e⟩ := exists_int_lift_of_reduction (φ := (algebraMap B₁ U).comp φ) (n := algebraMap B₁ U ∘ n) ((sq I).symm.trans hI) ok (signMatrix a)
    obtain ⟨y, rfl, h⟩ := h'.ex
    obtain ⟨η, c, rfl⟩ := univ2 _ h
    exact ⟨⟨η, RingHom.congr_fun c⟩, AlgHom.coe_ringHom_injective (frame_solution_ring_hom_ext ((AlgHom.comp_algebraMap _).trans θ.comp_algebraMap.symm)
      (frame_solution_ext (map_frame_solution h (mk I)) a e))⟩
end
theorem exists_nonsingular_normalization {K : Type} [Field K] {g : SquareMatrix s.N K} (u : IsUnit g) (k : IsUnit (killingMatrix2 s.L K).det) : ∃ J, (normalizationMatrix J g).det ≠ 0 := by
  let v (p : Fin s.N × Fin s.N) (c : {b // s.w b = 1}) : K := ∑ k, (s.L.c c p.1 k : K) * g k p.2
  have e (a : Vec2 s.N K) (h : ∀ b, s.w b ≠ 1 → a b = 0) (p) : v p ⬝ᵥ (fun c => a c) = (ad s.L K a * g) p.1 p.2 := by
    rw [ad_mul_entry, ← Fintype.sum_subtype_add_sum_subtype (s.w · = 1), Finset.sum_eq_zero fun (c : {b // ¬s.w b = 1}) _ => by
      rw [h _ c.2, mul_zero], add_zero]
    rfl
  have top : Submodule.span K (Set.range v) = ⊤ := by_contra fun o => by
    obtain ⟨f, hfNeZero, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 o)
    let a (b : Fin s.N) : K := if h : s.w b = 1 then f fun j => if ⟨b, h⟩ = j then 1 else 0 else 0
    have r (z) : f z = z ⬝ᵥ fun c => a c := (f.pi_apply_eq_sum_univ z).trans (Finset.sum_congr rfl fun c _ => by simp [a, c.2])
    have : a = 0 := ad_injective2 k (u.mul_right_cancel (Matrix.ext fun i j => by
      rw [← e a (fun b o => dif_neg o) (i, j), ← r, hf (Submodule.subset_span ⟨_, rfl⟩), ad_eq_ad_linear, map_zero, zero_mul]; rfl))
    exact hfNeZero (LinearMap.ext fun z => (r z).trans (by simp [this]))
  obtain ⟨f, f1, -, f2⟩ := Submodule.exists_fun_fin_finrank_span_eq K (Set.range v)
  let ε := Fintype.equivFinOfCardEq (α := {b // s.w b = 1}) (n := Module.finrank K (Submodule.span K (Set.range v))) (by rw [top]; simp)
  choose j hj using f1
  refine ⟨fun b => if h : s.w b = 1 then j (ε ⟨b, h⟩) else (b, b), fun o => ?_⟩
  obtain ⟨a, a0, h⟩ := exists_mulVec_eq_zero_iff.2 o
  have h b := (normalization_matrix_mul_vec _ g a b).symm.trans (congrFun h b)
  have z b (o : s.w b ≠ 1) : a b = 0 := (if_neg o).symm.trans (h b)
  have : (fun c : {b // s.w b = 1} => a c) = 0 := mulVec_injective_of_isUnit (linearIndependent_rows_iff_isUnit.1
    (show LinearIndependent K (of (f ∘ ε)).row from f2.comp ε ε.injective)) (funext fun b => by
      have := h b
      rw [if_pos b.2, dif_pos b.2, ← e a z, hj] at this
      rw [mulVec_zero]; exact this)
  exact a0 (funext fun b => if o : s.w b = 1 then congrFun this ⟨b, o⟩ else z b o)
theorem normalization_matrix_derivation {d : Derivation ℤ U U} {a : Vec2 s.N U} (h : CellAssignment P m J φ n g) (z : ∀ b, d (n b) = 0) (c : natSmulCancels P φ g d a) :
    normalizationMatrix J g *ᵥ a = fun b => if s.w b = 1 then (g * P.localPairing φ d) (J b).1 (J b).2 else
      (((s.w b : ℕ) : U) - 1) * (g *ᵥ (d ∘ φ ∘ P.h - P.localPairing φ d *ᵥ φ ∘ P.h)) b := funext fun b => by
  rw [normalization_matrix_mul_vec]
  split_ifs with o
  · rw [← c.2, Matrix.add_apply, map_apply, h.2.1 b o, z, zero_add]
  have e : d ∘ (g *ᵥ φ ∘ P.h) = 0 := ad_injective2 (units_of_frame_determinant_product h.2.2).2.1.2 (by rw [← map_derivation_ad, ad_frame_eq_grading h.1, map_derivation_grading_zero, ad_eq_ad_linear, map_zero])
  have e' : d ∘ (g *ᵥ φ ∘ P.h) = g.map d *ᵥ φ ∘ P.h + g *ᵥ d ∘ φ ∘ P.h :=
    funext fun i => congrFun₂ (derivation_map_mul2 d g (of fun i (_ : Unit) => φ (P.h i))) i ()
  rw [e, eq_sub_of_add_eq c.2, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ad_mul_vec_antisymm, ad_frame_eq_grading h.1] at e'
  rw [show g *ᵥ (d ∘ φ ∘ P.h - P.localPairing φ d *ᵥ φ ∘ P.h) = intervalGrading s U *ᵥ a by rw [mulVec_sub]; linear_combination -e', intervalGrading, mulVec_diagonal,
    ← mul_assoc, weight_sub_one_sq_of_ne_one o, one_mul]

variable {𝒬 : Finset (MvPolynomial (Fin s.N) ℤ)} {S : Finset (SquareMatrix s.N ℚ)}
variable (P 𝒬 S) in
structure PointCountHypotheses : Prop where
  ok : P.withinBounds
  kl : IsUnit (killingMatrix2 s.L ℂ).det
  ex : ∀ ε : B →+* ℂ, ∃ g, EquivariantBasisChanges P 𝒬 ε g
  out : ∀ (ε : B →+* ℂ) g, IsCompatibleGauge P ε g → ∃ δ ∈ S, ∀ Q ∈ 𝒬, invariantDefect P ε g Q = MvPolynomial.map (Rat.castHom ℂ) (rationalDefect δ Q)
variable (𝒬 S) in
def PreservesNonzeroCoefficientNumerators (k : Type) [Field k] : Prop := ∀ δ ∈ S, ∀ Q ∈ 𝒬, ∀ e, (((rationalDefect δ Q).coeff e).num : k) = 0 → (rationalDefect δ Q).coeff e = 0
theorem numerator_detection_complex : PreservesNonzeroCoefficientNumerators 𝒬 S ℂ := fun _ _ _ _ _ h => Rat.num_eq_zero.1 (Int.cast_eq_zero.1 h)
theorem frame_compatibility_map_iff (gi : IsCompatibleGauge P φ g) (ψ : U →+* U') : EquivariantBasisChanges P 𝒬 (ψ.comp φ) (g.map ψ) ↔ ∀ Q ∈ 𝒬, ∀ e, ψ ((invariantDefect P φ g Q).coeff e) = 0 :=
  (and_iff_right (frameCondition_map P gi ψ)).trans (forall₂_congr fun Q _ => by
    rw [← invariantDefect_eq_zero_iff P (frameCondition_map P gi ψ).1, ← invariantDefect_map P φ g gi.1, MvPolynomial.ext_iff]
    simp only [coeff_map]
    rfl)
variable (P 𝒬 J) in
def MatchedBasic (ε : B →+* ℂ) (n : Fin s.N → ℂ) (y : FrameVariable s → ℂ) : Prop := frameEquations P 1 J ε n y = 0 ∧ EquivariantBasisChanges P 𝒬 ε (hgZero2 y)
variable (hy : PointCountHypotheses P 𝒬 S)
include hy
theorem exists_frame_compatibility_detector (gi : IsCompatibleGauge P φ g) : ∃ r : U, (∀ θ : U →+* ℂ, θ r ≠ 0 → EquivariantBasisChanges P 𝒬 (θ.comp φ) (g.map θ)) ∧
    ∀ (k : Type) [Field k] (θ : U →+* k), PreservesNonzeroCoefficientNumerators 𝒬 S k → EquivariantBasisChanges P 𝒬 (θ.comp φ) (g.map θ) → θ r ≠ 0 := by
  classical
  choose! Q hQ e he using fun δ (h : ∃ Q ∈ 𝒬, ∃ e, (rationalDefect δ Q).coeff e ≠ 0) => h
  refine ⟨∏ δ ∈ S with ∃ Q ∈ 𝒬, ∃ e, (rationalDefect δ Q).coeff e ≠ 0, (((rationalDefect δ (Q δ)).coeff (e δ)).den * (invariantDefect P φ g (Q δ)).coeff (e δ) -
    ((rationalDefect δ (Q δ)).coeff (e δ)).num), fun θ h => ?_, fun k _ θ z h => ?_⟩
  · obtain ⟨δ, d, o⟩ := hy.out _ _ (frameCondition_map P gi θ)
    have o Q (q : Q ∈ 𝒬) e : θ ((invariantDefect P φ g Q).coeff e) = ((rationalDefect δ Q).coeff e : ℚ) := by
      rw [← coeff_map, invariantDefect_map P φ g gi.1, o Q q, coeff_map]; rfl
    refine (frame_compatibility_map_iff gi θ).2 fun Q' q e' => by_contra fun u => h ?_
    have b : ∃ Q ∈ 𝒬, ∃ e, (rationalDefect δ Q).coeff e ≠ 0 := ⟨Q', q, e', fun v => u (by rw [o Q' q, v, Rat.cast_zero])⟩
    rw [map_prod]
    refine Finset.prod_eq_zero (Finset.mem_filter.2 ⟨d, b⟩) ?_
    rw [map_sub, map_mul, o _ (hQ δ b), map_natCast, map_intCast, sub_eq_zero]
    exact_mod_cast Rat.den_mul_eq_num _
  · rw [map_prod]
    refine Finset.prod_ne_zero_iff.2 fun δ d => ?_
    obtain ⟨d, b⟩ := Finset.mem_filter.1 d
    rw [map_sub, map_mul, (frame_compatibility_map_iff gi θ).1 h _ (hQ δ b), mul_zero, zero_sub, neg_ne_zero, map_intCast]
    exact mt (z δ d _ (hQ δ b) _) (he δ b)
theorem exists_basic_open_frame_lift {φ : B →+* B₁} {n : Fin s.N → B₁} (c : B₁ →+* ℂ) {y} (h : MatchedBasic P J 𝒬 (c.comp φ) (c ∘ n) y) :
    ∃ (r : FrameSolutionRing P 1 J φ n) (b : B₁), c b ≠ 0 ∧ (∀ (θ : FrameSolutionRing P 1 J φ n →+* ℂ) x, θ.comp (hShiftIndep3 P 1 J φ n) = x → θ r ≠ 0 →
      MatchedBasic P J 𝒬 (x.comp φ) (x ∘ n) (θ ∘ frameCoordinate P 1 J φ n)) ∧ ∀ (k : Type) [Field k] [IsAlgClosed k] (x : B₁ →+* k), x b ≠ 0 →
        ∃ θ : FrameSolutionRing P 1 J φ n →+* k, θ.comp (hShiftIndep3 P 1 J φ n) = x ∧ θ r ≠ 0 := by
  obtain ⟨θ, rfl, rfl⟩ := univ2 c h.1
  obtain ⟨r, r1, r2⟩ := exists_frame_compatibility_detector hy (signMatrix (universal_frame_equations P 1 J φ n)).1
  obtain ⟨b, b1, b2⟩ := extendLie.R.exists_finite_valuation_conditions (frame_structure_map_etale 1 J φ n hy.ok) r _ (RingHom.ker_isPrime θ) (r2 ℂ θ numerator_detection_complex h.2)
  exact ⟨r, b, b1, fun η x e u => ⟨frame_equations_of_ring_hom η e, e ▸ r1 η u⟩, b2⟩
theorem exists_witness_decomposition (ε : B →+* ℂ) : ∃ J, ∃ b : MvPolynomial (Fin s.N) ℂ, b ≠ 0 ∧ ∀ n, eval n b ≠ 0 → ∃ y, MatchedBasic P J 𝒬 ε n y := by
  obtain ⟨g, h⟩ := hy.ex ε
  obtain ⟨J, d⟩ := exists_nonsingular_normalization h.1.1 hy.kl
  obtain ⟨y, rfl, e⟩ := CellAssignment.ex (m := 1) (J := J) ⟨h.1, fun _ _ => rfl, ((Nat.cast_ne_zero.2 one_ne_zero).isUnit.mul
    (two_ne_zero.isUnit.mul hy.kl)).mul (((isUnit_iff_isUnit_det _).1 h.1.1).mul d.isUnit)⟩
  have a (n : Fin s.N → ℂ) : (eval n).comp (C.comp ε) = ε ∧ eval n ∘ X = n := ⟨RingHom.ext fun _ => eval_C _, funext eval_X⟩
  obtain ⟨r, b, b1, b2, hValuesEq⟩ := exists_basic_open_frame_lift hy (φ := C.comp ε) (n := X) (eval _) (by rw [(a _).1, (a _).2]; exact ⟨e, h⟩)
  refine ⟨J, b, fun o => b1 (o ▸ map_zero _), fun n u => ?_⟩
  obtain ⟨θ, u, v⟩ := hValuesEq ℂ _ u
  have := b2 θ _ u v
  rw [(a _).1, (a _).2] at this
  exact ⟨_, this⟩
variable [IsDomain B] [CharZero B] [Algebra.FiniteType ℤ B]
theorem embedInterval {G : Set (Fin s.N → ℕ)} (hG : ∀ ε : B →+* ℂ, ∃ J, ∃ n ∈ G, ∃ y, MatchedBasic P J 𝒬 ε (Nat.cast ∘ n) y) : ∃ M : ℤ, M ≠ 0 ∧
    ∀ (V : ValuationSubring ℂ) (x : B →+* V), IsUnit (M : V) → ∃ J, ∃ n ∈ G, ∃ y, (∀ j, y j ∈ V) ∧
      MatchedBasic P J 𝒬 (V.subtype.comp x) (Nat.cast ∘ n) y := by
  obtain ⟨M, M0, h⟩ : ∃ M : ℤ, M ≠ 0 ∧ (M : B) ∈ Ideal.span {b | ∀ (V : ValuationSubring ℂ) (x : B →+* V), IsUnit (x b) →
      ∃ J, ∃ n ∈ G, ∃ y, (∀ j, y j ∈ V) ∧ MatchedBasic P J 𝒬 (V.subtype.comp x) (Nat.cast ∘ n) y} := by
    by_contra! o
    obtain ⟨ε, o⟩ := exists_complex_point_avoiding_integers _ o
    obtain ⟨J, n, hn, y, h⟩ := hG ε
    have a (x : B →+* ℂ) : x ∘ Nat.cast ∘ n = Nat.cast ∘ n := funext fun _ => map_natCast _ _
    obtain ⟨r, b, b1, b2, hValuesEq⟩ := exists_basic_open_frame_lift hy (φ := .id B) (n := Nat.cast ∘ n) ε (a ε ▸ h)
    refine b1 (o (Ideal.subset_span fun V x u => ?_))
    have := extendLie.R.residueField_isAlgClosed5 (V := V)
    obtain ⟨θ, c, v⟩ := hValuesEq _ ((IsLocalRing.residue V).comp x) (u.map (IsLocalRing.residue V)).ne_zero
    obtain ⟨η, ⟨rfl, rfl⟩, -⟩ := extendLie.R.etale_unique_lift_to_valuationSubring (frame_structure_map_etale 1 J _ _ hy.ok) V x θ c
    exact ⟨J, n, hn, _, fun j => (η _).2, a _ ▸ b2 (V.subtype.comp η) _ rfl fun z => v (by
      rw [RingHom.comp_apply, show η r = 0 from Subtype.ext z, map_zero])⟩
  exact ⟨M, M0, fun V x u => by_contra fun o => (Ideal.span_le (I := (IsLocalRing.maximalIdeal V).comap x)).2
    (by exact fun b q v => o (q V x v)) h (map_intCast x M ▸ u)⟩
theorem exists_regular_frame_neighborhood (scaleChain : φ.Etale) (gi : IsCompatibleGauge P φ g) {k : Type} [Field k] (θ : U →+* k) (z : PreservesNonzeroCoefficientNumerators 𝒬 S k) (h : EquivariantBasisChanges P 𝒬 (θ.comp φ) (g.map θ)) :
    ∃ r, θ r ≠ 0 ∧ ∀ (U' : Type) [CommRing U'] (ψ : U →+* U'), IsRegular (ψ r) → EquivariantBasisChanges P 𝒬 (ψ.comp φ) (g.map ψ) := by
  obtain ⟨r, r1, r2⟩ := exists_frame_compatibility_detector hy gi
  have scaleChain := (φ.etale_iff_formallyUnramified_and_smooth.1 scaleChain).2
  have := Algebra.FiniteType.isNoetherianRing ℤ B
  have := isReduced_of_smooth smooth_over_domain_reduced φ scaleChain
  have := finiteType_of_finite_presentation φ (RingHom.smooth_def.1 scaleChain).2
  refine ⟨r, r2 k θ z h, fun U' _ ψ u => (frame_compatibility_map_iff gi ψ).2 fun Q q e => u.left.mul_left_eq_zero_iff.1 ?_⟩
  rw [← map_mul, eq_zero_of_all_complex_points_zero (torsion_free_of_smooth φ scaleChain) (r * _) fun η => ?_, map_zero]
  rw [map_mul, mul_eq_zero, or_iff_not_imp_left]
  exact fun v => (frame_compatibility_map_iff gi η).1 (r1 η v) Q q e
theorem exists_frobenius_fixed_etale_lift {p e : ℕ} (hp : p.Prime) (he : 0 < e) {k : Type} [Field k] [CharP k p] {x : B →+* k} (hx : ∀ a, x a ^ p ^ e = x a)
    {g : SquareMatrix s.N k} (h : EquivariantBasisChanges P 𝒬 x g) (un : UniformResiduesBelowDepth s k) (z : PreservesNonzeroCoefficientNumerators 𝒬 S k) (lang : ∀ g : SquareMatrix s.N k, Lie.isAutomorphismMatrix s.L g → Commute g (intervalGrading s k) →
      (∀ Q ∈ 𝒬, hbStep (Int.castRingHom k) g Q = map (Int.castRingHom k) Q) → ∃ u : SquareMatrix s.N k, Lie.isAutomorphismMatrix s.L u ∧ Commute u (intervalGrading s k) ∧
        (∀ Q ∈ 𝒬, hbStep (Int.castRingHom k) u Q = map (Int.castRingHom k) Q) ∧ u.map (· ^ p ^ e) * g = u) :
    ∃ (U : Type) (_ : CommRing U) (ι : B →+* U) (g : SquareMatrix s.N U) (y : U →+* k), ι.Etale ∧ EquivariantBasisChanges P 𝒬 ι g ∧ y.comp ι = x ∧
      ∀ r, y r ^ p ^ e = y r := by
  have := ExpChar.prime (R := k) hp
  have fx : (iterateFrobenius k p e).comp x = x := RingHom.ext hx
  have h' := fx ▸ invariantFrame_map h (iterateFrobenius k p e)
  obtain ⟨a1, a2, a3⟩ := frame_quotient_centralizes h'.1 h.1
  obtain ⟨u, u1, hLeMul, hLangCond, u4⟩ := lang _ ⟨a1, a2⟩ a3 fun Q q => by
    rw [substitute_mul, h'.2 Q q]; exact sub_eq_zero.1 ((invariantDefect_eq_zero_iff P h.1.1).2 (h.2 Q q))
  have i : EquivariantBasisChanges P 𝒬 x (u * g) := ⟨normalizingFrame_mul_left h.1 ⟨u1.1, u1.2, hLeMul⟩, fun Q q => by rw [substitute_mul, hLangCond Q q, ← substitute_eq_linearSubstitution, h.2 Q q]⟩
  have f : (u * g).map (iterateFrobenius k p e) = u * g := by
    conv_rhs => rw [← u4, mul_assoc, nonsing_inv_mul_cancel_right _ _ ((isUnit_iff_isUnit_det _).1 h.1.1)]
    exact Matrix.map_mul
  obtain ⟨y, ⟨rfl, y2⟩, hySpec⟩ := exists_unique_frameRing_lift P (C ((2 * (killingMatrix2 s.L ℤ).det.natAbs : ℕ) : B) * 1) x _ i.1 (by
    have : (killingMatrix2 s.L k).det = ((killingMatrix2 s.L ℤ).det : k) := ((Int.castRingHom k).map_det _).symm
    rw [mul_one, eval₂Hom_C, map_natCast, Nat.cast_mul]
    refine un.1.mul (Ne.isUnit fun o => un.2.ne_zero ?_)
    rw [this, ← Int.sign_mul_natAbs (det _), Int.cast_mul, Int.cast_natCast, o, mul_zero])
  obtain ⟨U, _, ψ, η, b1, rfl, hValuesEq⟩ := smooth_etale_neighborhood_holds B _ k _ y p e hp he (frameBaseMap_smooth_away_killing square_zero_frame_lifting_holds P hy.ok 1 _
    (Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (dvd_mul_left _ _))) (dvd_mul_right _ _)) (RingHom.congr_fun
      (hySpec ((iterateFrobenius k p e).comp y) ⟨fx, (congrArg (·.map (iterateFrobenius k p e)) y2).trans f⟩))
  obtain ⟨r, r1, r2⟩ := exists_regular_frame_neighborhood hy b1 (frameCondition_map P (universalFrame_condition P _) ψ) η z (y2 ▸ i :)
  have c := IsLocalization.Away.lift_comp (S := Localization.Away r) r r1.isUnit
  exact ⟨Localization.Away r, _, _, _, _, extendLie.R.etale_comp2 b1 (RingHom.etale_algebraMap.2 (.of_isLocalizationAway r)),
    r2 _ _ (IsLocalization.Away.algebraMap_isUnit r).isRegular, RingHom.ext fun _ => RingHom.congr_fun c _, RingHom.congr_fun
      (IsLocalization.ringHom_ext (.powers r) (j := (iterateFrobenius k p e).comp _) (by
        rw [RingHom.comp_assoc, c]; exact RingHom.ext hValuesEq))⟩
variable {M : ℕ} (expDot : extendLie.IsEtaleCoordinates (algebraMap B (Localization.Away (M : B)) ∘ P.t))
include expDot
theorem comp (d : M ∣ m) {V : ValuationSubring ℂ} (x : B →+* V) (u : IsUnit (m : V)) {n : Fin s.N → ℕ} {y} (v : ∀ j, y j ∈ V)
    (h : MatchedBasic P J 𝒬 (V.subtype.comp x) (Nat.cast ∘ n) y) : ∃ (e : FrameSolutionRing P m J (.id B) (Nat.cast ∘ n)) (η : Localization.Away e →+* V),
      IsIdempotentElem e ∧ IsDomain (Localization.Away e) ∧ η.comp ((algebraMap _ _).comp (hShiftIndep3 P m J (.id B) (Nat.cast ∘ n))) = x ∧
        EquivariantBasisChanges P 𝒬 ((algebraMap _ (Localization.Away e)).comp (hShiftIndep3 P m J (.id B) (Nat.cast ∘ n)))
          (hgZero2 (algebraMap _ (Localization.Away e) ∘ frameCoordinate P m J (.id B) (Nat.cast ∘ n : _ → B))) := by
  lift y to FrameVariable s → V using v
  have a : CellAssignment P 1 J x (x ∘ Nat.cast ∘ n) (hgZero2 y) := signMatrix (funext fun i => Subtype.ext ((map_frame_equations V.subtype i).trans (by
    rw [show V.subtype ∘ x ∘ Nat.cast ∘ n = Nat.cast ∘ n from funext fun _ => map_natCast (V.subtype.comp x) _]
    exact congrFun h.1 i)))
  obtain ⟨-, a1, a2, a3⟩ := units_of_frame_determinant_product a.2.2
  obtain ⟨y', b, c⟩ := CellAssignment.ex (m := m) ⟨a.1, a.2.1, (u.mul (a1.1.mul a1.2)).mul (a2.mul a3)⟩
  obtain ⟨θ, rfl, rfl⟩ := univ2 (φ := .id B) x c
  have hSpecialization := frame_structure_map_etale m J (.id B) (Nat.cast ∘ n) hy.ok
  have gi := signMatrix (universal_frame_equations P m J (.id B) (Nat.cast ∘ n))
  have l := IsLocalization.Away.lift_comp (S := Localization.Away (M : B)) (g := hShiftIndep3 P m J (.id B) (Nat.cast ∘ n)) (M : B)
    (by rw [map_natCast]; exact isUnit_of_dvd_unit (Nat.cast_dvd_cast d) (units_of_frame_determinant_product gi.2.2).1)
  obtain ⟨E, e1, e2⟩ := extendLie.R.composeLeft _ _ _ ((extendLie.R.etale_coords_comp_iff expDot _).2 (FrobeniusChartsAndTransfer.E.etale_of_comp (RingHom.etale_algebraMap.2 (.of_isLocalizationAway (M : B)))
    (l ▸ hSpecialization))) 0 (.inl rfl)
  obtain ⟨e, heAdmissible, heSpec⟩ := e2 V θ (by simp)
  obtain ⟨heFirstCond, -, hSix, -⟩ := e1 e heAdmissible
  obtain ⟨r, r1, r2⟩ := exists_regular_frame_neighborhood hy hSpecialization gi.1 (V.subtype.comp θ) numerator_detection_complex (by
    have := h.2
    rwa [show hgZero2 (fun i => (y i : ℂ)) = _ from (congrArg (Matrix.map · V.subtype) b).symm] at this)
  have l := IsLocalization.Away.lift_comp (S := Localization.Away e) (g := θ) e (heSpec ▸ isUnit_one)
  exact ⟨e, _, sub_eq_zero.1 (by simpa using heFirstCond), hSix, RingHom.ext fun _ => RingHom.congr_fun l _, r2 _ _ (.of_ne_zero fun o => r1 (by
    rw [← l, RingHom.comp_apply, RingHom.comp_apply, o, map_zero, map_zero]))⟩
omit hy [Algebra.FiniteType ℤ B] in
theorem copyIndex (M0 : M ≠ 0) {t : Fin s.m → ℂ} (ht : AlgebraicIndependent ℤ t) : ∃ ε : B →+* ℂ, Function.Injective ε := by
  have l := powers_le_nonZeroDivisors_of_noZeroDivisors (Nat.cast_ne_zero (R := B) |>.2 M0)
  have := IsLocalization.isDomain_localization l
  obtain ⟨y, -, e⟩ := extendLie.R.exists_lift_with_ker_of_etale expDot (aeval t).toRingHom Ideal.isPrime_bot (((RingHom.injective_iff_ker_eq_bot _).1
    ((injective_iff_map_eq_zero _).2 fun a o => by_contra fun z => (extendLie.R.etale_map_isRegular expDot (.of_ne_zero z)).ne_zero o)).trans
      ((RingHom.injective_iff_ker_eq_bot _).1 ht).symm)
  exact ⟨y.comp (algebraMap _ _), ((RingHom.injective_iff_ker_eq_bot y).2 e).comp (IsLocalization.injective _ l)⟩

end PureShimuraBounds2.C.BoxRow
