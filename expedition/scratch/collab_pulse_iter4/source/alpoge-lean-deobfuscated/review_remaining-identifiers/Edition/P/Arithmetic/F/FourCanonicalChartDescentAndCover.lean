/- Reading edition
Descends four-canonical chart equations to the base field, proves degree and nonvanishing
properties, and constructs two charts whose good reduction loci cover all places.
-/

module
public import P.Arithmetic.G.GoodReductionCurveDatum
public import P.Arithmetic.P.PluricanonicalSectionsUnderAutomorphisms
public import P.Arithmetic.C.CoveringSeparatingPlaneCharts
public import P.Arithmetic.P.PlaneEquationCoefficientDescent

@[expose] public section

noncomputable section

namespace ArithmeticCore.FrobeniusProjectiveFiltration

open NumberField StatementData Polynomial coordinateData.V FunctionFields
open scoped Polynomial.Bivariate

namespace Datum3

variable {g d : ℕ} (X : Datum3 g d) {c : ℕ}

abbrev fourCanonicalDivisor : Divisor3 X.closure2 X.L := ((4 : ℕ) : ℤ) • differentialDivisor X.closure2 (algebraMap X.K X.L X.x)

def IsFourCanonicalChart {α : Type} [Fintype α] (e : α → X.K) (la : Fin 3 → α → Fin (c + 1)) (G : X.F[X][Y]) : Prop :=
  IsSeparatingPlaneChart X.fourCanonicalDivisor (fun i => algebraMap X.K X.L (evalLinearTriple e la i))
    (G.map (mapRingHom (algebraMap X.F X.closure2)))

def IsChartPairCover {α : Type} [Fintype α] (e : α → X.K) (la la' : Fin 3 → α → Fin (c + 1)) (G G' : X.F[X][Y]) : Prop :=
  ∀ P : Place2 X.closure2 X.L,
    IsRegularChartAt (algebraMap X.K X.L (chartX (evalLinearTriple e la))) (algebraMap X.K X.L (chartY (evalLinearTriple e la)))
      (G.map (mapRingHom (algebraMap X.F X.closure2))) P ∨
    IsRegularChartAt (algebraMap X.K X.L (chartX (evalLinearTriple e la'))) (algebraMap X.K X.L (chartY (evalLinearTriple e la')))
      (G'.map (mapRingHom (algebraMap X.F X.closure2))) P

structure PluricanonicalNumerator (u v : X.K) (G : X.F[X][Y]) (k : ℕ) (s : X.K) (N : X.F[X][Y]) : Prop where
  degree_lt : N.degree < (8 * g - 8 : ℕ)
  total_degree_le : TotalDegreeLE (k * (8 * g - 8) ^ 2) N
  eq : aevalAeval u v N * derivativeWrt X.F X.x u ^ k = s * aevalAeval u v (derivative G) ^ (k * (8 * g - 8))

variable {X} {α : Type} [Fintype α] {e : α → X.K} {la la' : Fin 3 → α → Fin (c + 1)} {G G' : X.F[X][Y]}

private theorem bivariate_base_change_injective :
    Function.Injective fun G : X.F[X][Y] => G.map (mapRingHom (algebraMap X.F X.closure2)) :=
  map_injective _ (map_injective _ (algebraMap X.F X.closure2).injective)

private theorem aevalAeval_base_change (u v : X.K) (q : X.F[X][Y]) :
    aevalAeval (algebraMap X.K X.L u) (algebraMap X.K X.L v) (q.map (mapRingHom (algebraMap X.F X.closure2))) =
      algebraMap X.K X.L (aevalAeval u v q) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.map_add, map_add, hp, hq]
  | monomial n p =>
    simp [← C_mul_X_pow_eq_monomial, aeval_map_algebraMap, aeval_algebraMap_apply]

private theorem algebraMap_chart_x (s : Fin 3 → X.K) :
    algebraMap X.K X.L (chartX s) = chartX fun i => algebraMap X.K X.L (s i) :=
  map_div₀ _ _ _

private theorem algebraMap_chart_y (s : Fin 3 → X.K) :
    algebraMap X.K X.L (chartY s) = chartY fun i => algebraMap X.K X.L (s i) :=
  map_div₀ _ _ _

private theorem base_change_is_separating : IsSeparatingElement X.closure2 (algebraMap X.K X.L X.x) :=
  separating_of_transcendental_map X.closure2 X.L X.transcendental

theorem four_canonical_degree (hg : 2 ≤ g) : X.fourCanonicalDivisor.degree = (8 * g - 8 : ℕ) := by
  have hd := (degree_and_dimension_differentialDivisor (base_change_is_separating (X := X))).1
  rw [X.genusEq] at hd
  rw [fourCanonicalDivisor, map_zsmul, hd, smul_eq_mul, Nat.cast_sub (by omega)]
  push_cast
  ring

theorem algebraMap_section_triple (i : Fin 3) :
    algebraMap X.K X.L (evalLinearTriple e la i) = evalLinearTriple (fun a => algebraMap X.K X.L (e a)) la i := by
  simp [evalLinearTriple, evalLinearForm, map_sum]

theorem exists_chart_equation {G₁ : X.closure2[X][Y]}
    (h : IsSeparatingPlaneChart X.fourCanonicalDivisor (evalLinearTriple (fun a => algebraMap X.K X.L (e a)) la) G₁) :
    ∃ G : X.F[X][Y], G.map (mapRingHom (algebraMap X.F X.closure2)) = G₁ ∧ X.IsFourCanonicalChart e la G := by
  have hm : evalLinearTriple (fun a => algebraMap X.K X.L (e a)) la = fun i => algebraMap X.K X.L (evalLinearTriple e la i) :=
    funext fun i => (algebraMap_section_triple i).symm
  rw [hm] at h
  have hp := h.isPlaneModel
  rw [← algebraMap_chart_x, ← algebraMap_chart_y] at hp
  obtain ⟨G₀, hG₀, -⟩ := hp.galois_descent (F := X.F)
  exact ⟨G₀, hG₀, by rw [IsFourCanonicalChart, hG₀]; exact h⟩

theorem IsFourCanonicalChart.plane_model (h : X.IsFourCanonicalChart e la G) :
    IsPlaneModel (chartX (evalLinearTriple e la)) (chartY (evalLinearTriple e la)) G := by
  have hc : IsSeparatingPlaneChart _ _ _ := h
  have hp := hc.isPlaneModel
  rw [← algebraMap_chart_x, ← algebraMap_chart_y] at hp
  obtain ⟨G₀, hG₀, h₀⟩ := hp.galois_descent (F := X.F)
  rwa [bivariate_base_change_injective hG₀] at h₀

theorem IsFourCanonicalChart.natDegree_eq3 (hg : 2 ≤ g) (h : X.IsFourCanonicalChart e la G) : G.natDegree = 8 * g - 8 := by
  have hc : IsSeparatingPlaneChart _ _ _ := h
  have := hc.natDegree_eq3
  rw [natDegree_map_eq_of_injective (map_injective _ (algebraMap X.F X.closure2).injective),
    four_canonical_degree hg] at this
  exact_mod_cast this

theorem IsFourCanonicalChart.total_degree_le (hg : 2 ≤ g) (h : X.IsFourCanonicalChart e la G) : TotalDegreeLE (8 * g - 8) G := by
  have hc : IsSeparatingPlaneChart _ _ _ := h
  have ht := hc.isDeg
  rw [natDegree_map_eq_of_injective (map_injective _ (algebraMap X.F X.closure2).injective),
    h.natDegree_eq3 hg] at ht
  exact ht.of_map_injective4 (algebraMap X.F X.closure2).injective

theorem IsFourCanonicalChart.ne_zero_of_ne_zero (h : X.IsFourCanonicalChart e la G) : evalLinearTriple e la 0 ≠ 0 ∧
    aevalAeval (chartX (evalLinearTriple e la)) (chartY (evalLinearTriple e la)) (derivative G) ≠ 0 ∧
    derivativeWrt X.F X.x (chartX (evalLinearTriple e la)) ≠ 0 := by
  have hc : IsSeparatingPlaneChart _ _ _ := h
  have hy := hc.isPlaneModel.derivative_ne_zero_iff_separating.2 hc.is_separating_parameter2
  rw [← algebraMap_chart_x, ← algebraMap_chart_y, derivative_map, aevalAeval_base_change] at hy
  have hx := (isSeparating_iff_derivative_ne_zero base_change_is_separating).1 hc.is_separating_parameter2
  rw [← algebraMap_chart_x, ← differential_base_change X.closure2 X.L X.transcendental] at hx
  refine ⟨fun h0 => hc.ne_zero_of_ne_zero.1 (by rw [h0, map_zero]), fun h0 => hy (by rw [h0, map_zero]),
    fun h0 => hx (by rw [h0, map_zero])⟩

theorem exists_covering_chart_pair (hg : 2 ≤ g) (hc : 8 * (8 * g - 8) ^ 4 ≤ c)
    (he : Submodule.span X.F (Set.range e) = X.indexedComponent 4) :
    ∃ (la la' : Fin 3 → α → Fin (c + 1)) (G G' : X.F[X][Y]), X.IsFourCanonicalChart e la G ∧ X.IsFourCanonicalChart e la' G' ∧
      X.IsChartPairCover e la la' G G' ∧
      ∀ P : Place2 X.closure2 X.L, P.ord2 (algebraMap X.K X.L (evalLinearTriple e la 0)) + X.fourCanonicalDivisor P ≤ 1 := by
  have hm (la : Fin 3 → α → Fin (c + 1)) : evalLinearTriple (fun a => algebraMap X.K X.L (e a)) la =
      fun i => algebraMap X.K X.L (evalLinearTriple e la i) := funext fun i => (algebraMap_section_triple i).symm
  have hSpanEq : Submodule.span X.closure2 (Set.range fun a => algebraMap X.K X.L (e a)) = riemannRochSpace X.fourCanonicalDivisor :=
    span_basis_eq_pluricanonical X.transcendental he
  have hg' : 2 * genus2 X.closure2 X.L + 1 ≤ 8 * g - 8 := by rw [X.genusEq]; omega
  obtain ⟨la, la', G₁, hLaProp, h₁, h₁', hAux, -, hcov⟩ :=
    exists_covering_separating_charts (four_canonical_degree hg) hg' (nonzeroNatCasts_of_charZero _ c) hc hSpanEq
  obtain ⟨G, hG, hChartEq⟩ := exists_chart_equation h₁
  obtain ⟨G', hG', hChartEqAlt⟩ := exists_chart_equation h₁'
  refine ⟨la, la', G, G', hChartEq, hChartEqAlt, fun P => ?_, fun P => ?_⟩
  · simpa only [hG, hG', hm, algebraMap_chart_x, algebraMap_chart_y] using hcov P
  · rw [algebraMap_section_triple]
    exact hAux P

theorem IsFourCanonicalChart.exists_bounded_numerator_for_section (hg : 2 ≤ g) (h : X.IsFourCanonicalChart e la G) {s : X.K} (hs : s ∈ X.indexedComponent 4) :
    ∃ A : X.F[X][Y], A.degree < (8 * g - 8 : ℕ) ∧ TotalDegreeLE (8 * g - 8) A ∧
      s / evalLinearTriple e la 0 * aevalAeval (chartX (evalLinearTriple e la)) (chartY (evalLinearTriple e la)) (derivative G) =
        aevalAeval (chartX (evalLinearTriple e la)) (chartY (evalLinearTriple e la)) A := by
  have hc : IsSeparatingPlaneChart _ _ _ := h
  have hinj := map_injective _ (algebraMap X.F X.closure2).injective
  have hs' : algebraMap X.K X.L s ∈ riemannRochSpace (((1 : ℕ) : ℤ) • X.fourCanonicalDivisor) := by
    rw [Nat.cast_one, one_smul]
    exact hs
  obtain ⟨q, hqMem, hqt, hq⟩ :=
    hc.isPlaneModel.exists_reduced_derivative_numerator hc.isDeg hc.is_separating_parameter2 ((hc.mem_iff_div_pow_mem_pole_space 1 _).1 hs')
  have hp := hc.isPlaneModel
  rw [natDegree_map_eq_of_injective hinj, h.natDegree_eq3 hg, Nat.add_sub_cancel_left] at hqt
  rw [← algebraMap_chart_x, ← algebraMap_chart_y] at hp hq
  rw [derivative_map, aevalAeval_base_change, pow_one, ← map_div₀, ← map_mul] at hq
  obtain ⟨A, hA, hAEq⟩ := hp.exists_coeffs_over_base_field (F := X.F) hqMem hq.symm
  subst hA
  refine ⟨A, ?_, hqt.of_map_injective4 (algebraMap X.F X.closure2).injective, hAEq.symm⟩
  rw [degree_map_eq_of_injective hinj, natDegree_map_eq_of_injective hinj, h.natDegree_eq3 hg] at hqMem
  exact hqMem

end Datum3

end ArithmeticCore.FrobeniusProjectiveFiltration
