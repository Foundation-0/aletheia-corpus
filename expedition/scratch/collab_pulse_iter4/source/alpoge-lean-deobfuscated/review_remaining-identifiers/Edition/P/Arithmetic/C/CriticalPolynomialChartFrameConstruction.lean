/- Reading edition
Controls heights of iterated critical polynomials and values, then uses a padded
derivative resultant and prescribed branch values to construct chart frame data.
-/

module
public import P.Arithmetic.H.HeightControlledCoefficientRing
public import P.Arithmetic.F.FourCanonicalChartDescentAndCover
public import P.Arithmetic.W.WeightedChartLineFrames
public import P.Arithmetic.I.IteratedCriticalValuePolynomials
public import P.Arithmetic.P.PolynomialCoversAndCriticalValues
public import P.Arithmetic.D.DerivativeResultantGoodReduction
public import P.Arithmetic.P.PolynomialDescentByJointDetection

@[expose] public section

noncomputable section

open NumberField Polynomial coordinateData.V FunctionFields
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

namespace heightControlledRing

variable {Ω : Type} {F : Ω → Type} [∀ o, Field (F o)] [∀ o, NumberField (F o)] {H : Ω → ℝ}

theorem rat_cast_mem (q : ℚ) : (fun o => (q : F o)) ∈ heightControlledRing F H := by
  have h1 := intCast_mem (heightControlledRing F H) q.num
  have h2 := inv_mem_regularSubalgebra (_root_.natCast_mem (heightControlledRing F H) q.den)
  convert (heightControlledRing F H).mul_mem h1 h2 using 1
  funext o
  simp [Rat.cast_def, div_eq_mul_inv]

theorem mv_polynomial_aeval_mem {ι : Type} (b : ι → ∀ o, F o) (hb : ∀ i, b i ∈ heightControlledRing F H) (p : MvPolynomial ι ℚ) :
    (fun o => MvPolynomial.aeval (fun i => b i o) p) ∈ heightControlledRing F H := by
  induction p using MvPolynomial.induction_on with
  | C q =>
    convert rat_cast_mem (F := F) (H := H) q using 1
    funext o
    simp
  | add p q hp hq =>
    convert (heightControlledRing F H).add_mem hp hq using 1
    funext o
    simp
  | mul_X p i hp =>
    convert (heightControlledRing F H).mul_mem hp (hb i) using 1
    funext o
    simp

theorem pad_monic_coeff_mem (D : (heightControlledRing F H)[X]) (N i : ℕ) :
    (fun o => (padMonic N (D.map (value2 o))).coeff i) ∈ heightControlledRing F H := by
  refine mem_of_zero_or_finite_choice (α := Fin (D.natDegree + 1) × Fin (D.natDegree + 1))
    (fun indexPair => ⟨fun o => (D.coeff indexPair.1).1 o * ((D.coeff indexPair.2).1 o)⁻¹,
      (heightControlledRing F H).mul_mem (D.coeff indexPair.1).2 (inv_mem_regularSubalgebra (D.coeff indexPair.2).2)⟩) fun o => ?_
  rw [padMonic, coeff_X_pow_mul', coeff_mul_C]
  split_ifs with h
  · by_cases hk : i - (N - (D.map (value2 o)).natDegree) ≤ D.natDegree
    · refine Or.inr ⟨(⟨_, Nat.lt_succ_of_le hk⟩,
        ⟨(D.map (value2 o)).natDegree, Nat.lt_succ_of_le natDegree_map_le⟩), ?_⟩
      rw [leadingCoeff, coeff_map, coeff_map]
      rfl
    · refine Or.inl ?_
      rw [coeff_eq_zero_of_natDegree_lt (natDegree_map_le.trans_lt (not_le.1 hk)), zero_mul]
  · exact Or.inl rfl

theorem iterated_critical_coeffs_values_mem {r : ℕ} (B : ∀ o, (F o)[X]) (hB : ∀ o, (B o).Monic) (hr : ∀ o, (B o).natDegree = r)
    (hc : ∀ i, (fun o => (B o).coeff i) ∈ heightControlledRing F H) :
    (∀ j, (fun o => (iteratedCriticalPolynomial r (B o)).coeff j) ∈ heightControlledRing F H) ∧
      ∀ i, (fun o => iteratedCriticalValues r (B o) i) ∈ heightControlledRing F H := by
  obtain ⟨p, a, hpa⟩ := exists_universal_rational_formulas r
  refine ⟨fun j => ?_, fun i => ?_⟩
  · convert mv_polynomial_aeval_mem (fun i : Fin r => fun o => (B o).coeff i) (fun i => hc i) (p j) using 1
    funext o
    exact (hpa (F o) (B o) (hB o) (hr o)).1 j
  · convert mv_polynomial_aeval_mem (fun i : Fin r => fun o => (B o).coeff i) (fun i => hc i) (a i) using 1
    funext o
    exact (hpa (F o) (B o) (hB o) (hr o)).2 i

end heightControlledRing

theorem exists_equality_pattern_representatives {N : ℕ} (p : Fin N → Fin N → Prop) :
    ∃ (r : ℕ) (first : Fin r → Fin N), ∀ (K : Type) (v : Fin N → K), (∀ i j, p i j ↔ v i = v j) →
      Function.Injective (fun k => v (first k)) ∧ ∀ i, ∃ k, v (first k) = v i := by
  classical
  set T : Finset (Fin N) := Finset.univ.filter fun i => ∀ j, p j i → i ≤ j
  refine ⟨T.card, fun k => (T.equivFin.symm k).1, fun K v hvIff => ⟨fun k k' hkEq => ?_, fun i => ?_⟩⟩
  · have h1 := (Finset.mem_filter.1 (T.equivFin.symm k).2).2
    have h2 := (Finset.mem_filter.1 (T.equivFin.symm k').2).2
    have hle := h2 _ ((hvIff _ _).2 hkEq)
    have hLe := h1 _ ((hvIff _ _).2 hkEq.symm)
    exact T.equivFin.symm.injective (Subtype.ext (le_antisymm hLe hle))
  · have hFilterNonempty : (Finset.univ.filter fun j => p j i).Nonempty := ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, (hvIff i i).2 rfl⟩⟩
    set j := (Finset.univ.filter fun j => p j i).min' hFilterNonempty
    have hj : p j i := (Finset.mem_filter.1 (Finset.min'_mem _ hFilterNonempty)).2
    have hjMem : j ∈ T := Finset.mem_filter.2 ⟨Finset.mem_univ _, fun j' hj' => Finset.min'_le (Finset.univ.filter fun j => p j i) j'
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, (hvIff _ _).2 (((hvIff _ _).1 hj').trans ((hvIff _ _).1 hj))⟩)⟩
    refine ⟨T.equivFin ⟨j, hjMem⟩, ?_⟩
    simp only [Equiv.symm_apply_apply]
    exact (hvIff _ _).1 hj

namespace Datum3

variable {g d c : ℕ} {X : Datum3 g d} {α : Type} [Fintype α] {e : α → X.K} {la : Fin 3 → α → Fin (c + 1)}
  {G : X.F[X][Y]}

theorem IsFourCanonicalChart.padded_resultant_monic_nat_degree (hg : 2 ≤ g) (h : X.IsFourCanonicalChart e la G) :
    (padMonic (2 * (8 * g - 8) ^ 2) (derivativeResultant2 (8 * g - 8) G)).Monic ∧
      (padMonic (2 * (8 * g - 8) ^ 2) (derivativeResultant2 (8 * g - 8) G)).natDegree = 2 * (8 * g - 8) ^ 2 := by
  have hc : IsSeparatingPlaneChart _ _ _ := h
  obtain ⟨-, hCoverProp, hCritical, -⟩ := hc.isPlaneModel.iterated_critical_cover_properties (h.natDegree_eq3 hg) (h.total_degree_le hg) rfl
  exact ⟨hCoverProp, hCritical⟩

theorem IsFourCanonicalChart.critical_polynomial_degree_and_order (hg : 2 ≤ g) (h : X.IsFourCanonicalChart e la G) {ι : Type} {a : ι → X.F}
    (ha : ∀ i, ∃ k, a k = iteratedCriticalValues (2 * (8 * g - 8) ^ 2)
      (padMonic (2 * (8 * g - 8) ^ 2) (derivativeResultant2 (8 * g - 8) G)) i) :
    MonicOfDegree (2 * (8 * g - 8) ^ 2).factorial
        (iteratedCriticalPolynomial (2 * (8 * g - 8) ^ 2) (padMonic (2 * (8 * g - 8) ^ 2) (derivativeResultant2 (8 * g - 8) G))) ∧
      ∀ t : X.L, t = algebraMap X.K X.L (aeval (chartX (evalLinearTriple e la))
        (iteratedCriticalPolynomial (2 * (8 * g - 8) ^ 2) (padMonic (2 * (8 * g - 8) ^ 2) (derivativeResultant2 (8 * g - 8) G)))) →
      ∀ P : Place2 X.closure2 X.L, P.1 (algebraMap X.K X.L (chartX (evalLinearTriple e la))) ≤ 1 →
        (∀ i, P.ev t ≠ algebraMap X.F X.closure2 (a i)) → P.ord2 (t - algebraMap X.closure2 X.L (P.ev t)) = 1 := by
  have hc : IsSeparatingPlaneChart _ _ _ := h
  have hp := hc.isPlaneModel
  rw [show chartX (fun i => algebraMap X.K X.L (evalLinearTriple e la i)) = algebraMap X.K X.L (chartX (evalLinearTriple e la))
      from (map_div₀ _ _ _).symm,
    show chartY (fun i => algebraMap X.K X.L (evalLinearTriple e la i)) = algebraMap X.K X.L (chartY (evalLinearTriple e la))
      from (map_div₀ _ _ _).symm] at hp
  obtain ⟨-, -, -, hIterCover, hCoverSpec, hspec⟩ := hp.iterated_critical_cover_properties (h.natDegree_eq3 hg) (h.total_degree_le hg) rfl
  refine ⟨monic_of_degree_of_natDegree_eq hIterCover hCoverSpec, fun t ht P hx ha' => ?_⟩
  have hMapDegree : (G.map (mapRingHom (algebraMap X.F X.closure2))).natDegree = 8 * g - 8 := by
    rw [natDegree_map_eq_of_injective (map_injective _ (algebraMap X.F X.closure2).injective), h.natDegree_eq3 hg]
  have hae : aeval (algebraMap X.K X.L (chartX (evalLinearTriple e la)))
      ((iteratedCriticalPolynomial (2 * (8 * g - 8) ^ 2) (padMonic (2 * (8 * g - 8) ^ 2) (derivativeResultant2 (8 * g - 8) G))).map
        (algebraMap X.F X.closure2)) = t := by
    rw [aeval_map_algebraMap, aeval_algebraMap_apply, ht]
  have key := hp.good_at_away_from_critical_values (a := fun i => algebraMap X.F X.closure2
    (iteratedCriticalValues (2 * (8 * g - 8) ^ 2) (padMonic (2 * (8 * g - 8) ^ 2) (derivativeResultant2 (8 * g - 8) G)) i))
    (fun b hb => hspec b (by rwa [hMapDegree] at hb)) hx (fun i => by
      obtain ⟨k, hk⟩ := ha i
      rw [hae, ← hk]
      exact ha' k)
  rw [hae] at key
  exact key.2.2

end Datum3

theorem Datum3.exists_chart_frame_of_critical_values {s : WeightedBasisSetup} {d : ℕ} {X : Datum3 s.σ.g d}
    {e : Fin (gridDimension s.σ.g d) → X.K} (γ : s.σ.Γ → ExtendedGridPoint s.σ.g d) (hExists33 : ∀ c, ∃ G, X.IsFourCanonicalChart e (γ c) G)
    {G₀ G₁ : X.F[X][Y]} (h₀ : X.IsFourCanonicalChart e (γ s.σ.baseChart) G₀) (h₁ : X.IsFourCanonicalChart e (γ (s.σ.base 1)) G₁)
    (hcov : X.IsChartPairCover e (γ (s.σ.base 0)) (γ (s.σ.base 1)) G₀ G₁)
    (hValLe31 : ∀ P : Place2 X.closure2 X.L,
      P.ord2 (algebraMap X.K X.L (evalLinearTriple e (γ s.σ.baseChart) 0)) + X.fourCanonicalDivisor P ≤ 1)
    (hd : s.β.d = (2 * (8 * s.σ.g - 8) ^ 2).factorial) (hr : 2 ≤ s.β.r) {a : Fin s.β.r → X.F}
    (ha : Function.Injective a)
    (hCoeffs7 : ∀ i, ∃ k, a k = iteratedCriticalValues (2 * (8 * s.σ.g - 8) ^ 2)
      (padMonic (2 * (8 * s.σ.g - 8) ^ 2) (derivativeResultant2 (8 * s.σ.g - 8) G₀)) i)
    (hLocal61 : ∀ l (hl : l ∉ X.S), ∃ c c' : s.σ.Γ, X.HasReducedChartPair e (X.place l hl) (γ c) (γ c')) :
    ∃ C : ChartFrameData γ X e, C.π = iteratedCriticalPolynomial (2 * (8 * s.σ.g - 8) ^ 2)
      (padMonic (2 * (8 * s.σ.g - 8) ^ 2) (derivativeResultant2 (8 * s.σ.g - 8) G₀)) ∧ C.a = a := by
  classical
  choose G hG using hExists33
  have hG₀ : G (s.σ.base 0) = G₀ := (hG _).plane_model.unique2 h₀.plane_model
  have hG₁ : G (s.σ.base 1) = G₁ := (hG _).plane_model.unique2 h₁.plane_model
  obtain ⟨hMon, hDegEq⟩ := h₀.critical_polynomial_degree_and_order s.σ.two_le hCoeffs7
  refine ⟨⟨G, iteratedCriticalPolynomial (2 * (8 * s.σ.g - 8) ^ 2)
      (padMonic (2 * (8 * s.σ.g - 8) ^ 2) (derivativeResultant2 (8 * s.σ.g - 8) G₀)), a,
    fun l => if hl : l ∈ X.S then (s.σ.baseChart, s.σ.baseChart) else
      ((hLocal61 l hl).choose, (hLocal61 l hl).choose_spec.choose), hG, ?_, hValLe31, ?_, hr, ha, hDegEq, fun l hl => ?_⟩,
    rfl, rfl⟩
  · rw [hG₀, hG₁]
    exact hcov
  · rw [hd]
    exact hMon
  · simp only [hl, ↓reduceDIte]
    exact (hLocal61 l hl).choose_spec.choose_spec

end ArithmeticCore.FrobeniusProjectiveFiltration
