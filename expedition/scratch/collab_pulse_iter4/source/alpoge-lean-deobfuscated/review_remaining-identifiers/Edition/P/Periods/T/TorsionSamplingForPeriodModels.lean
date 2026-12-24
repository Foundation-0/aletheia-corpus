/- Reading edition
Constructs quotient period representations, proves a torsion sampling criterion for
section vanishing, and derives algebraic theta evaluations and equations describing model
images.
-/

import P.Periods.T.ThetaCertificateSearchCriteria
import P.Periods.T.ThetaQuarticRootOfUnityRelations
import P.Periods.I.ImportedModelVanishingTransfer
import P.Periods.T.ThetaTranslateSpanAndModelExistence
import P.Periods.A.AlgebraicityFromThetaFourthPowers
import P.AdditionalResults.T.ThetaRelationsUnderFieldEmbeddings

namespace PeriodLatticeRealization

open Transcendence.K Transcendence.K.PiIExponential Matrix AbelianVarietyGalois MvPolynomial

variable {g k m N M r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {κ : ℂ} {e : AlgNumbers →+* ℂ}

def latticeHom (g : ℕ) : ((Fin g → ℤ) × (Fin g → ℤ)) →+ V (Fin g) := .mk' localShiftPoint latticePoint_add

noncomputable def periodRepresentationOfLattice (h : CellAssignment Ω) (k₀ : k ≠ 0) {L : AddSubgroup ((Fin g → ℤ) × (Fin g → ℤ))}
    (hL : ∀ l, k • l ∈ L) : ThetaCoverData g k (V (Fin g) ⧸ L.map (latticeHom g)) ⊥ where
  Ω := Ω
  map := QuotientAddGroup.mk' _
  action := 1
  siegelProof := h
  ne_zero := k₀
  surjective := QuotientAddGroup.mk'_surjective _
  integral a ha := ((QuotientAddGroup.eq_zero_iff a).1 ha).imp fun _ e => e.2.symm
  exponent l := (QuotientAddGroup.eq_zero_iff _).2 ⟨_, hL l, map_nsmul (latticeHom g) k l⟩
  conjugate σ := by
    obtain rfl : σ = 1 := Subsingleton.elim ..
    refine ⟨thetaChar Ω, h.holomorphic, fun l hl => ?_, fun n _ => ⟨.id, 1, fun a _ => ⟨rfl, (one_mul _).symm, fun _ _ => rfl⟩⟩⟩
    obtain ⟨l, -, rfl⟩ := (QuotientAddGroup.eq_zero_iff l).1 hl
    rw [← map_nsmul]
    refine (h.translate_lattice_thetaChar _).trans ?_
    rw [Even.neg_one_zpow, one_smul]
    rw [Prod.smul_fst, smul_dotProduct, nsmul_eq_mul]
    exact Even.mul_right (by decide) _

theorem IsWeightedAutomorphic.eq_zero_of_vanish_on_torsion_grid {F : V (Fin g) → ℂ} (hF : IsWeightedAutomorphic N Ω r F) (h : CellAssignment Ω) (hN : Even N) (M₀ : M ≠ 0)
    (hM : N * r ∣ M) (z : ∀ l : LayeredIndex (Fin g) (N * M), F (scaledShiftPoint M (up l)) = 0) : F = 0 := by
  by_contra F₀
  obtain ⟨l, hl⟩ := hF.exists_torsion_representation h hN M₀ hM F₀
  have := NeZero.mk (mul_ne_zero (left_ne_zero_of_mul (ne_zero_of_dvd_ne_zero M₀ hM)) M₀)
  have M₁ : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 M₀
  obtain ⟨s, hs⟩ := reduce2 (m := N * M) l
  obtain ⟨q, hq⟩ := hs 0
  rw [show up (0 : LayeredIndex (Fin g) (N * M)) = 0 from rfl, zero_add, zero_add] at hq
  have e : scaledShiftPoint M l = scaledShiftPoint M (up s) + (N : ℝ) • localShiftPoint q := by
    rw [hq, scaledShiftPoint, scaledShiftPoint, latticePoint_add, latticePoint_zsmul]
    push_cast
    match_scalars <;> field_simp
  exact mul_ne_zero (ex_ne_zero _) (e ▸ hl) ((congrFun (hF.period q) _).trans (z s))

theorem isAlgebraic_theta_torsion_ratio (h : CellAssignment Ω) (hKappaNe6 : κ ≠ 0) (alg : ∀ b, IsAlgebraic ℚ (thetaNullValue 8 Ω b / κ)) (M₀ : M ≠ 0)
    (two : 2 ∣ M) (hM : N ∣ M) (l) (b : LayeredIndex (Fin g) N) : IsAlgebraic ℚ (trivialAbelianVariety N Ω (scaledShiftPoint M l) b / κ) := by
  have root {ζ : ℂ} (k : IsOfFinOrder ζ) : IsAlgebraic ℚ ζ := by
    obtain ⟨n, n₀, e⟩ := isOfFinOrder_iff_pow_eq_one.1 k
    exact .of_pow n₀ (e ▸ isAlgebraic_one)
  obtain ⟨n, s, q⟩ := theta_division_eq_phase_mul_value h M₀ hM l b
  rw [q, mul_div_assoc, ← ex_int_mul]
  refine IsAlgebraic.mul (by simpa using isAlgebraic_ex_rat (n * (1 / M ^ (2 : ℕ))))
    (algebraic_of_fourth_power_relations (α := LayeredIndex (Fin g) 2) (y := fun s => thetaNullValue M Ω s / κ) (fun s => ?_) s)
  obtain ⟨u, s', t, hu, q⟩ := exists_quartic_theta_relation h M₀ two s
  have two : ((2 ^ g : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by positivity)
  refine ⟨fun d => ((2 ^ g : ℕ) : ℂ)⁻¹ * (u d * (thetaConstantsLevelEight Ω (t d) / κ) ^ 3), s', fun d =>
    (isAlgebraic_natCast _).inv.mul ((root (hu d)).mul (.pow ?_ 3)), ?_⟩
  · rw [← (inv_mul_eq_iff_eq_mul₀ (ex_ne_zero _)).2 (theta_level_eight_eq_phase_mul_constant h (t d)), mul_div_assoc]
    exact (isAlgebraic_ex_rat _).inv.mul (alg _)
  · rw [div_pow, ← inv_mul_cancel_left₀ two (thetaNullValue M Ω s ^ 4), q, Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun d _ => by field_simp

namespace ThetaCoverData
variable {C : Type} [AddCommGroup C] {X : ThetaCoverData g k C ⊥}

theorem IsThetaForm2.galois_one {F : V (Fin g) → ℂ} (h : X.IsThetaForm2 F) (σ) : X.IntertwinesGalois σ F F := by
  obtain rfl : σ = 1 := Subsingleton.elim ..
  intro n a a' _ ha e
  rw [map_one, Module.End.one_apply, eq_comm, ← sub_eq_zero, ← map_sub] at e
  obtain ⟨z, hz⟩ := sym_integral_of_map_eq_zero e ha
  rw [show (16 * n) • a' = (16 * n) • a + 16 • n • (a' - a) by module]
  refine (h.add_sixteen_nsmul_eq_of_integral (by rw [map_nsmul, e, smul_zero]) (z := 128 * z) ?_).symm
  rw [sym_nsmul_right] at hz
  rw [sym_nsmul_left, sym_nsmul_right]
  push_cast at hz ⊢
  linear_combination 128 * hz

theorem exists_theta_basis (hKappaNe6 : κ ≠ 0) (M₀ : M ≠ 0) (hM : 16 * k ∣ M)
    (alg : ∀ b, IsAlgebraic ℚ (thetaNullValue 8 X.Ω b / κ)) {w : LayeredIndex (Fin g) (16 * k * M) → LayeredIndex (Fin g) (16 * k) → AlgNumbers}
    (hw : ∀ l b, trivialAbelianVariety (16 * k) X.Ω (scaledShiftPoint M (up l)) b = κ * e (w l b)) {v : Fin m → _ → AlgNumbers}
    (span : Submodule.span AlgNumbers (Set.range v) =
      Submodule.span AlgNumbers ((fun b l => w l b) '' {b | IsDualLatticeVector X.map.ker ((16 : ℝ) • point2 b)})) :
    ∃ ψ : Fin m → V (Fin g) → ℂ, X.IsAdapted5 ψ ∧ (∀ i l, ψ i (scaledShiftPoint M (up l)) = e (v i l)) ∧
      ∀ i (n : ℕ) x, n ≠ 0 → X.map (n • x) = 0 → IsAlgebraic ℚ (ψ i x) := by
  have add {F G} (h : X.IsThetaForm2 F) (h' : X.IsThetaForm2 G) : X.IsThetaForm2 (F + G) := ⟨h.1.add h'.1, fun l hl =>
    (_root_.funext fun a => mul_add ..).trans (congrArg₂ (· + ·) (h.2 l hl) (h'.2 l hl))⟩
  have zero : X.IsThetaForm2 0 := by simpa using (is_lattice_theta_char (X := X)).smul 0
  have value {b} (hb : IsDualLatticeVector X.map.ker ((16 : ℝ) • point2 b)) (x) : X.val_translate b x = trivialAbelianVariety (16 * k) X.Ω x b := by
    rw [val_translate, ite_eq_left hb, theta_const_eq_translate X.siegelProof]
  have lift : ∀ u ∈ Submodule.span AlgNumbers (Set.range v), ∃ F, X.IsThetaForm2 F ∧ (∀ l, F (scaledShiftPoint M (up l)) = e (u l)) ∧
      ∀ (n : ℕ) x, n ≠ 0 → X.map (n • x) = 0 → IsAlgebraic ℚ (F x) := fun u hu => by
    rw [span] at hu
    induction hu using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨b, hb, rfl⟩ := h
      refine ⟨_, (is_lattice_theta_translate_value b).smul κ⁻¹, fun l => ?_, fun n x n₀ hx => ?_⟩
      · rw [Pi.smul_apply, value hb, hw, smul_eq_mul, inv_mul_cancel_left₀ hKappaNe6]
      · obtain ⟨l, hl⟩ := X.integral _ (map_nsmul_eq_zero_of_dvd hx (dvd_mul_left n M))
        obtain rfl : x = scaledShiftPoint (M * n) l := by
          rw [scaledShiftPoint, ← hl, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ (Nat.cast_ne_zero.2 (mul_ne_zero M₀ n₀))]
        rw [Pi.smul_apply, value hb, smul_eq_mul, inv_mul_eq_div]
        exact isAlgebraic_theta_torsion_ratio X.siegelProof hKappaNe6 alg (mul_ne_zero M₀ n₀)
          ((Dvd.dvd.trans ⟨8 * k, by ring⟩ hM).mul_right n) (hM.mul_right n) l b
    | zero => exact ⟨0, zero, fun _ => (map_zero e).symm, fun _ _ _ _ => isAlgebraic_zero⟩
    | add _ _ _ _ h h' =>
      obtain ⟨F, a, b, c⟩ := h
      obtain ⟨G, a', b', c'⟩ := h'
      exact ⟨_, add a a', fun l => by simp [b, b'], fun n x n₀ hx => (c n x n₀ hx).add (c' n x n₀ hx)⟩
    | smul t _ _ h =>
      obtain ⟨F, a, b, c⟩ := h
      exact ⟨_, a.smul (e t), fun l => by simp [b], fun n x n₀ hx =>
        (((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic t).algHom e.toRatAlgHom).mul (c n x n₀ hx)⟩
  choose ψ theta val alg using fun i => lift _ (Submodule.subset_span ⟨i, rfl⟩)
  refine ⟨ψ, ⟨theta, fun σ i => (theta i).galois_one σ, fun b => ?_⟩, val, alg⟩
  by_cases hb : IsDualLatticeVector X.map.ker ((16 : ℝ) • point2 b)
  swap
  · rw [val_translate, ite_eq_right hb]
    exact zero_mem _
  obtain ⟨t, ht⟩ := (Submodule.mem_span_range_iff_exists_fun AlgNumbers).1 (span.ge (Submodule.subset_span ⟨b, hb, rfl⟩))
  have := (add (is_lattice_theta_translate_value b) (Finset.sum_induction (s := Finset.univ) _ _ (fun _ _ => add) zero
    fun i _ => (theta i).smul (-(κ * e (t i))))).isSection2.eq_zero_of_vanish_on_torsion_grid X.siegelProof (Even.mul_right (by decide) k) M₀
      (by rwa [mul_one]) fun l => by
        simp [value hb, hw, val, show w l b = _ from (congrFun ht l).symm, Finset.mul_sum, mul_assoc]
  rw [eq_neg_of_add_eq_zero_left this]
  exact neg_mem (sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))

theorem ProjectiveEmbedding.span_relations_iff {ψ : Fin m → V (Fin g) → ℂ} {f Λ} (h : X.ProjectiveEmbedding ψ f Λ) (s : X.IsAdapted5 ψ) (M₀ : M ≠ 0)
    (hM : 16 * k * relationDegree2 g (16 * k) ∣ M) {v : Fin m → LayeredIndex (Fin g) (16 * k * M) → AlgNumbers}
    (val : ∀ i l, ψ i (scaledShiftPoint M (up l)) = e (v i l)) {S : Set ((Fin (relationDegree2 g (16 * k)) → Fin m) → AlgNumbers)}
    (kernel : ∀ u, (∀ l, ∑ μ, u μ * ∏ j, v (μ j) l = 0) ↔ u ∈ Submodule.span AlgNumbers S) {y : Fin m → ℂ} (y₀ : y ≠ 0) :
    (∃ z, ∃ a : ℂ, y = a • f z) ↔ ∀ Q ∈ S, ∑ μ, e (Q μ) * ∏ j, y (μ j) = 0 := by
  refine ⟨fun ⟨z, a, q⟩ Q hQ => ?_, fun all => by_contra fun off => ?_⟩
  · obtain ⟨P, hP⟩ := X.siegelProof.exists_differential_equiv_rat
    obtain ⟨x, rfl⟩ := hP ▸ P.surjective z
    obtain ⟨c, -, hc⟩ := h.value x
    have hom : (∑ μ, MvPolynomial.C (e (Q μ)) * ∏ j, MvPolynomial.X (μ j) : MvPolynomial (Fin m) ℂ).IsHomogeneous
        (relationDegree2 g (16 * k)) := IsHomogeneous.sum _ _ _ fun μ _ => IsHomogeneous.C_mul (by
      simpa using IsHomogeneous.prod Finset.univ _ (fun _ => 1) fun j _ => isHomogeneous_X ℂ (μ j)) _
    have sec := IsWeightedAutomorphic.eval (w := 1) (x := fun x i => ψ i x) (fun i => (s.isTheta i).isSection2) hom
    simp only [map_sum, map_mul, eval_C, map_prod, eval_X] at sec
    have zero := congrFun (sec.eq_zero_of_vanish_on_torsion_grid X.siegelProof (Even.mul_right (by decide) k) M₀ hM fun l => by
      simpa [val] using congrArg e ((kernel Q).2 (Submodule.subset_span hQ) l)) (16 • x)
    simp only [q, hc, smul_smul, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, mul_left_comm (e _),
      ← Finset.mul_sum]
    rw [show ∑ μ, e (Q μ) * ∏ j, ψ (μ j) (16 • x) = 0 from zero]
    simp
  · obtain ⟨Q, hQ, zero, ne⟩ := h.exists_homogeneous_chart_numerator s y₀ fun z c q => off ⟨z, c, q⟩
    obtain ⟨w, rfl⟩ := PolyIntegerPoints.exists_monomial_expansion4 _ Q hQ
    simp only [map_sum, map_mul, eval_C, map_prod, eval_X] at zero ne
    clear hQ hM
    generalize relationDegree2 g (16 * k) = d at *
    refine ne ((diagonalEqualizer.K.Determinant4.linear_relations_map_iff e (· ∈ Set.univ) (fun (μ : Fin d → Fin m) l => ∏ j, v (μ j) l)
      fun μ => ∏ j, y (μ j)).2 (fun u hu => ?_) w fun l _ => by simpa only [map_prod, ← val] using zero _)
    replace hu := (kernel u).1 fun l => hu l trivial
    induction hu using Submodule.span_induction with
    | mem Q hQ => exact all Q hQ
    | zero => simp
    | add _ _ _ _ a b => simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib, a, b, add_zero]
    | smul t _ _ a => simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, ← Finset.mul_sum, a, mul_zero]

end ThetaCoverData

end PeriodLatticeRealization
