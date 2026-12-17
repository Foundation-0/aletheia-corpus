/- Reading edition
Uses a valuation-subring covering condition to express an inverse chart ratio
polynomially, clears denominators with a bounded factorial, and controls integer
polynomial evaluations at finite places.
-/

module
public import P.Consequences.P.ProductCompatibilityBoundStatements
public import P.Consequences.N.NumberFieldPlaceEstimates
public import P.Vojta.P.PolynomialCoefficientNormEstimates
public import P.Vojta.A.ArithmeticAndEvaluationBoundProjections

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open NumberField MvPolynomial ArithmeticCore.V.Vojta

namespace ValuativeChartBound

section Bounds
variable {G G' : ℕ → ℕ}

theorem lt_growth (hG : Good G) (b : ℕ) : b < G b := by
  have h1 : b + 2 ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
  have := hG.2 b
  omega

theorem iterate_le_iterate_of_le6 (hG : Good G) (b : ℕ) {i j : ℕ} (hij : i ≤ j) : G^[i] b ≤ G^[j] b := by
  induction hij with
  | refl => exact le_rfl
  | step _ ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (lt_growth hG _).le

theorem add_le_iterate (hG : Good G) (b n : ℕ) : b + n ≤ G^[n] b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have := lt_growth hG (G^[n] b)
    omega

theorem two_pow_le_growth (hG : Good G) (b : ℕ) : 2 ^ b ≤ G b :=
  calc 2 ^ b ≤ (b + 2) ^ b := Nat.pow_le_pow_left (by omega) _
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G b := hG.2 b

theorem factorial_le_growth (hG : Good G) (b : ℕ) : b.factorial ≤ G b :=
  calc b.factorial ≤ b ^ b := Nat.factorial_le_pow b
    _ ≤ (b + 2) ^ b := Nat.pow_le_pow_left (by omega) _
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G b := hG.2 b

theorem iterate_le_lift_of_le_99_3 (hIndexJ : IteratedLift 1 G G') (g : ℕ) {n : ℕ} (hn : n ≤ 99) : G^[n] g ≤ G' g := by
  have h2 : G^[n] g ≤ G^[G^[99] g] g :=
    iterate_le_iterate_of_le6 hIndexJ.1 g (by have := add_le_iterate hIndexJ.1 g 99; omega)
  have h3 : jump2 G g ≤ G' g := by simpa using hIndexJ.2 g
  exact h2.trans h3

def chartDenominator (G : ℕ → ℕ) (g : ℕ) : ℕ := (2 ^ G^[5] g).factorial

theorem chart_denominator_le_lift (hIndexJ : IteratedLift 1 G G') (g : ℕ) : chartDenominator G g ≤ G' g := by
  have hG := hIndexJ.1
  calc chartDenominator G g ≤ G (2 ^ G^[5] g) := factorial_le_growth hG _
    _ ≤ G (G (G^[5] g)) := hG.1 (two_pow_le_growth hG _)
    _ = G^[7] g := by simp only [Function.iterate_succ_apply']
    _ ≤ G' g := iterate_le_lift_of_le_99_3 hIndexJ g (by norm_num)

end Bounds

section FieldLemmas2
variable {α K L : Type} [Field K] [Field L]

lemma exists_clear_inverse_variables (S : Finset α) (q : MvPolynomial (α ⊕ α) ℤ) :
    ∃ (n : ℕ) (q' : MvPolynomial α ℤ), ∀ (M : Type) [Field M] (v : α → M),
      (∀ i, i ∈ S ↔ v i ≠ 0) →
        aeval (Sum.elim v fun i => (v i)⁻¹) q * (∏ i ∈ S, v i) ^ n = aeval v q' := by
  classical
  induction q using MvPolynomial.induction_on with
  | C a => exact ⟨0, C a, fun M _ v _ => by simp⟩
  | add p q hp hq =>
    obtain ⟨n₁, p', hp'⟩ := hp
    obtain ⟨n₂, q', hq'⟩ := hq
    refine ⟨n₁ + n₂, p' * (∏ i ∈ S, X i) ^ n₂ + q' * (∏ i ∈ S, X i) ^ n₁, fun M _ v hWitness => ?_⟩
    simp only [map_add, map_mul, map_pow, map_prod, aeval_X, ← hp' M v hWitness, ← hq' M v hWitness]
    ring
  | mul_X p a hp =>
    obtain ⟨n, p', hp'⟩ := hp
    cases a with
    | inl i =>
      exact ⟨n, p' * X i, fun M _ v hWitness => by
        simp only [map_mul, aeval_X, Sum.elim_inl, ← hp' M v hWitness]; ring⟩
    | inr i =>
      by_cases hi : i ∈ S
      · refine ⟨n + 1, p' * ∏ j ∈ S.erase i, X j, fun M _ v hWitness => ?_⟩
        have h0 : v i ≠ 0 := (hWitness i).1 hi
        simp only [map_mul, map_prod, aeval_X, Sum.elim_inr, ← hp' M v hWitness, ← Finset.mul_prod_erase S v hi]
        field_simp
        ring
      · refine ⟨0, 0, fun M _ v hWitness => ?_⟩
        have h0 : v i = 0 := by
          by_contra h
          exact hi ((hWitness i).2 h)
        simp [h0]

def withInverses (v : α → L) : α ⊕ α → L := Sum.elim v fun a => (v a)⁻¹

lemma specialises_with_inverses [Finite α] {ξ : α → K} {x : α → L} (h : Specialises2 ξ x)
    (hx : ∀ i, ξ i ≠ 0 ↔ x i ≠ 0) : Specialises2 (withInverses ξ) (withInverses x) := by
  classical
  have := Fintype.ofFinite α
  intro q hq
  obtain ⟨n, q', hq'⟩ := exists_clear_inverse_variables (Finset.univ.filter fun i => ξ i ≠ 0) q
  have h1 := hq' K ξ fun i => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have h2 := hq' L x fun i => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hx i
  rw [withInverses] at hq
  rw [hq, zero_mul] at h1
  have h3 := h q' h1.symm
  rw [← h2] at h3
  rw [withInverses]
  refine (mul_eq_zero.mp h3).resolve_right (pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun i hi => ?_))
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  exact (hx i).1 hi

end FieldLemmas2

variable {r N : ℕ}

abbrev ChartCoordinateIndex (r N : ℕ) := Option (Fin N) × Fin (r + 1)

abbrev ChartRatioIndex (r N : ℕ) := Option (Fin (r + 1) ⊕ (Fin N × Fin (r + 1)))

def chartCoordProduct (a b : ChartCoordinateIndex r N) : MvPolynomial (ChartCoordinateIndex r N ⊕ ChartCoordinateIndex r N) ℤ := X (.inl a) * X (.inr b)

@[simp] lemma aeval_ratio_poly {M : Type} [Field M] (v : ChartCoordinateIndex r N → M) (a b : ChartCoordinateIndex r N) :
    aeval (withInverses v) (chartCoordProduct a b) = v a * (v b)⁻¹ := by
  simp [chartCoordProduct, withInverses]

def activeChartIndices {K : Type} [Field K] (Λ : Fin (r + 1) → Finset (Fin (r + 1))) (ξ : ChartCoordinateIndex r N → K) :
    Set (Fin N × Fin (r + 1)) :=
  {k | Λ k.2 = ∅ ∧ ξ (some k.1, k.2) ≠ 0}

open Classical in
def chartRatioPolynomial (S : Set (Fin N × Fin (r + 1))) (o : Fin (r + 1)) (ch : Fin N × Fin (r + 1) → Fin (r + 1))
    (i : Fin N × Fin (r + 1)) : ChartRatioIndex r N → MvPolynomial (ChartCoordinateIndex r N ⊕ ChartCoordinateIndex r N) ℤ
  | none => chartCoordProduct (some i.1, i.2) (some i.1, ch i)
  | some (.inl l) => chartCoordProduct (none, l) (none, o)
  | some (.inr k) =>
    if k ∈ S then chartCoordProduct (some k.1, k.2) (some k.1, ch k) * chartCoordProduct (some i.1, ch i) (some i.1, i.2) else 1

theorem inv_ratio_mem_adjoin_of_cover {K : Type} [Field K] [CharZero K] (Λ : Fin (r + 1) → Finset (Fin (r + 1)))
    (ξ : ChartCoordinateIndex r N → K)
    (H : ∀ O : ValuationSubring K, (∀ c : ℚ, (c : K) ∈ O) → HasIntegralChartWithEmptyBoundary Λ O (fun l => ξ (none, l)) →
      ∃ j, HasIntegralChartWithEmptyBoundary Λ O fun l => ξ (some j, l))
    {o : Fin (r + 1)} {ch : Fin N × Fin (r + 1) → Fin (r + 1)} {i : Fin N × Fin (r + 1)} (ho : Λ o = ∅)
    (hXiNe4 : ξ (none, o) ≠ 0) (hi : i ∈ activeChartIndices Λ ξ) (hch : ∀ k ∈ activeChartIndices Λ ξ, ξ (some k.1, ch k) ≠ 0) :
    (aeval (withInverses ξ) (chartRatioPolynomial (activeChartIndices Λ ξ) o ch i none))⁻¹ ∈
      Algebra.adjoin ℚ (Set.range fun b => aeval (withInverses ξ) (chartRatioPolynomial (activeChartIndices Λ ξ) o ch i b)) := by
  classical
  set S := activeChartIndices Λ ξ
  set z : ChartRatioIndex r N → K := fun b => aeval (withInverses ξ) (chartRatioPolynomial S o ch i b)
  set A := Algebra.adjoin ℚ (Set.range z)
  have hzMem : ∀ b, z b ∈ A := fun b => Algebra.subset_adjoin ⟨b, rfl⟩
  have hu : z none = ξ (some i.1, i.2) * (ξ (some i.1, ch i))⁻¹ := by simp [z, chartRatioPolynomial]
  have hXiNeZero : ξ (some i.1, i.2) ≠ 0 := hi.2
  have hc0 : ξ (some i.1, ch i) ≠ 0 := hch i hi
  have hu0 : z none ≠ 0 := by rw [hu]; exact mul_ne_zero hXiNeZero (inv_ne_zero hc0)
  by_contra hnot
  let f : A.toSubring := ⟨z none, hzMem none⟩
  have hI : Ideal.span {f} ≠ ⊤ := by
    intro htop
    obtain ⟨v, hWitness⟩ := (Ideal.span_singleton_eq_top.mp htop).exists_right_inv
    apply hnot
    have h1 : z none * (v : K) = 1 := congrArg Subtype.val hWitness
    rw [inv_eq_of_mul_eq_one_right h1]
    exact v.2
  obtain ⟨V, hRangeLe, hV⟩ := Ideal.image_subset_nonunits_valuationSubring _ hI
  have hQ : ∀ c : ℚ, (c : K) ∈ V := fun c => by
    have := hRangeLe (Subalgebra.algebraMap_mem A c)
    simpa using this
  have hint : HasIntegralChartWithEmptyBoundary Λ V (fun l => ξ (none, l)) := by
    refine ⟨o, ho, hXiNe4, fun l => ?_⟩
    have := hRangeLe (hzMem (some (.inl l)))
    simpa [z, chartRatioPolynomial, div_eq_mul_inv] using this
  obtain ⟨j, o', ho', hNonzero, hQMem⟩ := H V hQ hint
  have hk : (j, o') ∈ S := ⟨ho', hNonzero⟩
  have hXiChNeZero : ξ (some j, ch (j, o')) ≠ 0 := hch _ hk
  have h1 : z (some (.inr (j, o'))) ∈ V := hRangeLe (hzMem _)
  have h2 : ξ (some j, ch (j, o')) / ξ (some j, o') ∈ V := hQMem _
  have h3 : (z none)⁻¹ ∈ V := by
    have e : (z none)⁻¹ = z (some (.inr (j, o'))) * (ξ (some j, ch (j, o')) / ξ (some j, o')) := by
      rw [hu]
      simp only [z, chartRatioPolynomial, if_pos hk, map_mul, aeval_ratio_poly]
      field_simp
    rw [e]
    exact mul_mem h1 h2
  have hlt : V.valuation (z none) < 1 := (V.mem_nonunits_iff).1 (hV ⟨f, Ideal.subset_span rfl, rfl⟩)
  have hle := (V.valuation_le_one_iff _).mpr h3
  have h5 := congrArg V.valuation (mul_inv_cancel₀ hu0)
  rw [map_mul, map_one] at h5
  exact lt_irrefl _ (h5 ▸ (mul_le_of_le_one_right' hle).trans_lt hlt)

theorem exists_int_eq_factorial_mul_rat {G : ℕ → ℕ} (hBox11 : Size2.BoxEstimates G) {E : IndependentParameterField} {g : ℕ} (hτ : Fintype.card E.τ ≤ g)
    (hy : ∀ l, AlgOfSize2 g E.y (E.y l)) {q : E.K} (hq : q ∈ (⊥ : IntermediateField ℚ E.K))
    (hs : AlgOfSize2 g E.y q) : ∃ n : ℤ, (((2 ^ G g).factorial : ℕ) : E.K) * q = n := by
  classical
  obtain ⟨a, b, -, hb, hbEvalNeZero, hab⟩ := hBox11.2.2.2.2.1 E g E.τ E.y q ⟨hτ, hτ, hy⟩ hs ((bot_le : (⊥ : IntermediateField ℚ E.K) ≤ gen E.y) hq)
  obtain ⟨q₀, rfl⟩ := IntermediateField.mem_bot.mp hq
  have hPolyEq : C q₀ * map (algebraMap ℤ ℚ) b - map (algebraMap ℤ ℚ) a = 0 := by
    apply E.indep
    simp only [map_sub, map_mul, aeval_C, aeval_map_algebraMap, map_zero]
    rw [mul_comm, hab, sub_self]
  have hb' : b ≠ 0 := fun h => hbEvalNeZero (by simp [h])
  obtain ⟨β, hβ⟩ := (MvPolynomial.ne_zero_iff).mp hb'
  have hcoeff : (b.coeff β : ℚ) * q₀ = a.coeff β := by
    have := MvPolynomial.eq_zero_iff.mp hPolyEq β
    simp only [coeff_sub, coeff_C_mul, coeff_map, algebraMap_int_eq, eq_intCast] at this
    linear_combination this
  have hle : (b.coeff β).natAbs ≤ 2 ^ G g :=
    (Finset.single_le_sum (f := fun a => (b.coeff a).natAbs) (fun _ _ => Nat.zero_le _)
      (mem_support_iff.mpr hβ)).trans hb.2
  have hdvd : (b.coeff β).natAbs ∣ (2 ^ G g).factorial :=
    Nat.dvd_factorial (Int.natAbs_pos.mpr hβ) hle
  obtain ⟨e, he⟩ := Int.natAbs_dvd.mp (Int.natCast_dvd_natCast.mpr hdvd)
  refine ⟨e * a.coeff β, ?_⟩
  have hFactorialEq : (((2 ^ G g).factorial : ℕ) : E.K) = ((b.coeff β * e : ℤ) : E.K) := by exact_mod_cast he
  rw [hFactorialEq]
  have hc : ((b.coeff β : ℤ) : E.K) * ((q₀ : ℚ) : E.K) = ((a.coeff β : ℤ) : E.K) := by
    have := congrArg (algebraMap ℚ E.K) hcoeff
    simpa using this
  simp only [Int.cast_mul, eq_ratCast] at hc ⊢
  calc (b.coeff β : E.K) * e * q₀ = e * ((b.coeff β : E.K) * q₀) := by ring
    _ = e * a.coeff β := by rw [hc]

theorem exists_int_poly_of_scaled_coeffs {ι K : Type} [Field K] [CharZero K] {L : IntermediateField ℚ K} (p : MvPolynomial ι L)
    (D : ℕ) (hp : ∀ a, ∃ n : ℤ, (D : K) * (p.coeff a : K) = n) :
    ∃ p' : MvPolynomial ι ℤ, ∀ z : ι → K, aeval z p' = D * aeval z p := by
  classical
  choose n hn using hp
  refine ⟨∑ a ∈ p.support, monomial a (n a), fun z => ?_⟩
  conv_rhs => rw [p.as_sum]
  simp only [map_sum, aeval_monomial, Finset.mul_sum, algebraMap_int_eq, eq_intCast, ← hn]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [IntermediateField.algebraMap_apply]
  ring

variable {G : ℕ → ℕ}

theorem alg_of_size_coord_ratio (hA : Size2.ArithmeticSizeBounds G) (hG : Good G) {E : IndependentParameterField} {g : ℕ} {ξ : ChartCoordinateIndex r N → E.K}
    (hF : ∀ v, AlgOfSize2 g E.y (ξ v)) (a b : ChartCoordinateIndex r N) : AlgOfSize2 (G (G g)) E.y (ξ a * (ξ b)⁻¹) :=
  (hA E (G g) _ _ ((hF a).mono (lt_growth hG g).le) (Size2.ArithmeticSizeBounds.inv2 hA (hF b))).2.1

theorem alg_of_size_chart_ratio_eval (hA : Size2.ArithmeticSizeBounds G) (hG : Good G) {E : IndependentParameterField} {g : ℕ} {ξ : ChartCoordinateIndex r N → E.K}
    (hF : ∀ v, AlgOfSize2 g E.y (ξ v)) (S : Set (Fin N × Fin (r + 1))) (o : Fin (r + 1))
    (ch : Fin N × Fin (r + 1) → Fin (r + 1)) (i : Fin N × Fin (r + 1)) (b : ChartRatioIndex r N) :
    AlgOfSize2 (G (G (G g))) E.y (aeval (withInverses ξ) (chartRatioPolynomial S o ch i b)) := by
  classical
  rcases b with _ | (l | k)
  · simpa [chartRatioPolynomial] using (alg_of_size_coord_ratio hA hG hF _ _).mono (lt_growth hG _).le
  · simpa [chartRatioPolynomial] using (alg_of_size_coord_ratio hA hG hF _ _).mono (lt_growth hG _).le
  · by_cases hk : k ∈ S
    · simpa [chartRatioPolynomial, hk] using (hA E _ _ _ (alg_of_size_coord_ratio hA hG hF (some k.1, k.2) (some k.1, ch k))
        (alg_of_size_coord_ratio hA hG hF (some i.1, ch i) (some i.1, i.2))).2.1
    · have h1 := Size2.ArithmeticSizeBounds.intCast2 hA (hF (none, 0)) 1 (by simp [Nat.one_le_two_pow])
      have h2 : AlgOfSize2 (G (G (G g))) E.y ((1 : ℤ) : E.K) :=
        h1.mono ((lt_growth hG _).le.trans (lt_growth hG _).le)
      simpa [chartRatioPolynomial, hk] using h2

theorem exists_chart_denominator_identity (hBox11 : Size2.BoxEstimates G) (hG : Good G) {E : IndependentParameterField} {g : ℕ}
    {ξ : ChartCoordinateIndex r N → E.K} (hF : E.StructuralData g ξ) (S : Set (Fin N × Fin (r + 1))) (o : Fin (r + 1))
    (ch : Fin N × Fin (r + 1) → Fin (r + 1)) (i : Fin N × Fin (r + 1))
    (hu0 : aeval (withInverses ξ) (chartRatioPolynomial S o ch i none) ≠ 0)
    (hmem : (aeval (withInverses ξ) (chartRatioPolynomial S o ch i none))⁻¹ ∈
      Algebra.adjoin ℚ (Set.range fun b => aeval (withInverses ξ) (chartRatioPolynomial S o ch i b))) :
    ∃ P : MvPolynomial (ChartRatioIndex r N) ℤ, (chartDenominator G g : E.K) =
      aeval (withInverses ξ) (chartRatioPolynomial S o ch i none) *
        aeval (fun b => aeval (withInverses ξ) (chartRatioPolynomial S o ch i b)) P := by
  classical
  set z : ChartRatioIndex r N → E.K := fun b => aeval (withInverses ξ) (chartRatioPolynomial S o ch i b)
  set u := z none
  have hA := hBox11.arithmetic
  set g₁ := G (G (G g))
  have hgg : g < G g := lt_growth hG g
  have hg₁ : G g ≤ g₁ := (lt_growth hG _).le.trans (lt_growth hG _).le
  have hsize : ∀ b, AlgOfSize2 g₁ E.y (z b) := alg_of_size_chart_ratio_eval hA hG hF.2.2 S o ch i
  have hρ : AlgOfSize2 g₁ E.y u⁻¹ := by
    have := (alg_of_size_coord_ratio hA hG hF.2.2 (some i.1, ch i) (some i.1, i.2)).mono (lt_growth hG (G (G g))).le
    convert this using 1
    simp [u, z, chartRatioPolynomial]
  let c : Empty → E.K := fun e => e.elim
  have hc : E.StructuralData g₁ c := ⟨hF.1.trans (hgg.le.trans hg₁), by simp, fun e => e.elim⟩
  have hcard : Fintype.card (ChartRatioIndex r N) ≤ g₁ := by
    have h1 : Fintype.card (ChartRatioIndex r N) = Fintype.card (ChartCoordinateIndex r N) + 1 := by
      simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; ring
    have := hF.2.1
    omega
  have hDataSpec : E.StructuralData g₁ z := ⟨hF.1.trans (hgg.le.trans hg₁), hcard, hsize⟩
  have hint : IsIntegral (Algebra.adjoin (gen c) (Set.range z)) u⁻¹ := by
    have hle : Algebra.adjoin ℚ (Set.range z) ≤
        (Algebra.adjoin (gen c) (Set.range z)).restrictScalars ℚ :=
      Algebra.adjoin_le Algebra.subset_adjoin
    have h2 := isIntegral_algebraMap (R := Algebra.adjoin (gen c) (Set.range z)) (A := E.K)
      (x := ⟨u⁻¹, hle hmem⟩)
    exact h2
  obtain ⟨W, hWMonic, -, hWBound, hW⟩ := hBox11.integral2 E g₁ Empty (ChartRatioIndex r N) c z u⁻¹ hc hDataSpec hρ hint
  have hbot : gen c = ⊥ := by rw [gen, Set.range_eq_empty, IntermediateField.adjoin_empty]
  have hy : ∀ l, AlgOfSize2 (G g₁) E.y (E.y l) := fun l =>
    ((hA E g (ξ (none, 0)) (ξ (none, 0)) (hF.2.2 _) (hF.2.2 _)).2.2.2.2.1 l).mono (hG.1 (hgg.le.trans hg₁))
  have hτ : Fintype.card E.τ ≤ G g₁ := hF.1.trans (hgg.le.trans (hg₁.trans (lt_growth hG _).le))
  have hCoeffInt : ∀ k a, ∃ n : ℤ, (chartDenominator G g : E.K) * ((W.coeff k).coeff a : E.K) = n := by
    intro k a
    have hCoeffRat : ((W.coeff k).coeff a : E.K) ∈ (⊥ : IntermediateField ℚ E.K) := hbot ▸ ((W.coeff k).coeff a).2
    exact exists_int_eq_factorial_mul_rat hBox11 hτ hy hCoeffRat ((hWBound k).2 a)
  choose coeffWitness hCoeffEvalEq using fun k => exists_int_poly_of_scaled_coeffs (W.coeff k) (chartDenominator G g) (hCoeffInt k)
  set m := W.natDegree
  refine ⟨-(∑ k ∈ Finset.range m, coeffWitness k * X none ^ (m - 1 - k)), ?_⟩
  have hsum : ∑ k ∈ Finset.range (m + 1), aeval z (W.coeff k) * u⁻¹ ^ k = 0 := by
    rw [Polynomial.eval₂_eq_sum_range] at hW
    simpa using hW
  have hmul : ∑ k ∈ Finset.range (m + 1), aeval z (W.coeff k) * u ^ (m - k) = 0 := by
    have := congrArg (· * u ^ m) hsum
    simp only [Finset.sum_mul, zero_mul] at this
    rw [← this]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkLe18 : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have e : u ^ m = u ^ (m - k) * u ^ k := by rw [← pow_add, Nat.sub_add_cancel hkLe18]
    have huNeZero : u ≠ 0 := hu0
    rw [e, inv_pow]
    field_simp
  have hlast : aeval z (W.coeff m) = 1 := by
    rw [show W.coeff m = 1 from hWMonic.coeff_natDegree, map_one]
  rw [Finset.sum_range_succ, hlast, Nat.sub_self, pow_zero, mul_one] at hmul
  simp only [map_neg, map_sum, map_mul, map_pow, aeval_X, hCoeffEvalEq]
  have hTermEq : ∀ k ∈ Finset.range m, u * ((chartDenominator G g : E.K) * aeval z (W.coeff k) * z none ^ (m - 1 - k)) =
      (chartDenominator G g : E.K) * (aeval z (W.coeff k) * u ^ (m - k)) := by
    intro k hk
    have hkLe18 : m - k = (m - 1 - k) + 1 := by have := Finset.mem_range.mp hk; omega
    rw [hkLe18, pow_succ]
    ring
  rw [mul_neg, Finset.mul_sum, Finset.sum_congr rfl hTermEq, ← Finset.mul_sum]
  have h1 : ∑ k ∈ Finset.range m, aeval z (W.coeff k) * u ^ (m - k) = -1 := by linear_combination hmul
  rw [h1]
  ring

theorem finite_place_aeval_int_le_one {F ι : Type} [Field F] [NumberField F] (w : FinitePlace F)
    (P : MvPolynomial ι ℤ) (v : ι → F) (hWitness : ∀ b, w (v b) ≤ 1) : w (aeval v P) ≤ 1 := by
  have := MvPolynomial.eval₂_mem (s := (SimultaneousNonintegrality.FinitePlaceExt2.valuationSubring2 w).toSubring)
    (f := algebraMap ℤ F) (p := P) (v := v) (fun a _ => by rw [eq_intCast]; exact intCast_mem _ _) hWitness
  exact this

end ValuativeChartBound

open ValuativeChartBound in
theorem valuative_chart_bound_holds : FinitePlaceTransferReduction := by
  classical
  intro G G' hIndexJ hT E g r N Λ ξ hF H
  have hG := hIndexJ.1
  have hBox11 : Size2.BoxEstimates G := hT.1
  set Z := Finset.univ.filter fun v : ChartCoordinateIndex r N => ξ v ≠ 0 with hDataZ
  have hgLe : g ≤ G' g := by simpa using iterate_le_lift_of_le_99_3 hIndexJ g (n := 0) (by norm_num)
  refine ⟨∏ v ∈ Z, X v, chartDenominator G g, ?_, ?_, Nat.factorial_pos _, chart_denominator_le_lift hIndexJ g, ?_⟩
  · have hb := Bounded2.abelianProd Z (fun v => (X v : MvPolynomial (ChartCoordinateIndex r N) ℤ)) (g := 1) (fun v _ => bounded_X v)
    refine hb.mono ?_
    have : Z.card ≤ g := (Finset.card_filter_le _ _).trans (by simpa using hF.2.1)
    omega
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun v hWitness => by simpa [hDataZ] using hWitness
  · intro F _ _ x hs hxh w hw hint
    have hxv : ∀ v, ξ v ≠ 0 ↔ x v ≠ 0 := by
      intro v
      constructor
      · intro hWitness
        rw [map_prod] at hxh
        simpa using Finset.prod_ne_zero_iff.mp hxh v (by simp [hDataZ, hWitness])
      · intro hxv hWitness
        exact hxv (by simpa using hs (X v) (by simpa using hWitness))
    obtain ⟨o, ho, hxo, hl⟩ := hint
    by_contra hno
    push_neg at hno
    have hEmptyNeZero : ∀ k : Fin N × Fin (r + 1), Λ k.2 = ∅ → x (some k.1, k.2) ≠ 0 →
        ∃ l, w (x (some k.1, k.2)) < w (x (some k.1, l)) := by
      intro k hk hNonzero
      by_contra h
      push_neg at h
      exact hno k.1 ⟨k.2, hk, hNonzero, h⟩
    choose! ch hch using hEmptyNeZero
    have hXiNe4 : ξ (none, o) ≠ 0 := (hxv _).2 hxo
    set S := activeChartIndices Λ ξ with hS
    have hSSpec : ∀ k ∈ S, Λ k.2 = ∅ ∧ x (some k.1, k.2) ≠ 0 := fun k hk => ⟨hk.1, (hxv _).1 hk.2⟩
    have hpos : ∀ a : F, a ≠ 0 → 0 < w a := fun a ha =>
      lt_of_le_of_ne (apply_nonneg w _) (Ne.symm ((map_ne_zero w).mpr ha))
    have hxChNeZero : ∀ k ∈ S, x (some k.1, ch k) ≠ 0 := by
      intro k hk h0
      have := hch k (hSSpec k hk).1 (hSSpec k hk).2
      rw [h0, map_zero] at this
      exact absurd this (not_lt.mpr (apply_nonneg w _))
    have hXiChNeZero2 : ∀ k ∈ S, ξ (some k.1, ch k) ≠ 0 := fun k hk => (hxv _).2 (hxChNeZero k hk)
    obtain ⟨j₀, pt0, hZeroChart, hSubNeZero, -⟩ := H ⊤ (fun _ => trivial) ⟨o, ho, hXiNe4, fun _ => trivial⟩
    set T := Finset.univ.filter fun k => k ∈ S with hT
    have hTNonempty : T.Nonempty := ⟨(j₀, pt0), by simp [hT, hS, activeChartIndices, hZeroChart, hSubNeZero]⟩
    obtain ⟨i, hiMem, hmax⟩ :=
      T.exists_max_image (fun k => w (x (some k.1, k.2) / x (some k.1, ch k))) hTNonempty
    have hi : i ∈ S := by simpa [hT] using hiMem
    have hmem := inv_ratio_mem_adjoin_of_cover Λ ξ H ho hXiNe4 hi hXiChNeZero2
    have hu0 : aeval (withInverses ξ) (chartRatioPolynomial S o ch i none) ≠ 0 := by
      simpa [chartRatioPolynomial] using ⟨hi.2, hXiChNeZero2 i hi⟩
    obtain ⟨P, hP⟩ := exists_chart_denominator_identity hBox11 hG hF S o ch i hu0 hmem
    set Q : MvPolynomial (ChartRatioIndex r N) ℤ := C ((chartDenominator G g : ℕ) : ℤ) - X none * P with hQDef
    have hQ : aeval (withInverses ξ) (bind₁ (chartRatioPolynomial S o ch i) Q) = 0 := by
      rw [aeval_bind₁]
      simp only [hQDef, map_sub, map_mul, aeval_C, aeval_X, algebraMap_int_eq, eq_intCast, Int.cast_natCast, map_natCast]
      rw [← hP, sub_self]
    have hQx := specialises_with_inverses hs hxv _ hQ
    rw [aeval_bind₁] at hQx
    simp only [hQDef, map_sub, map_mul, aeval_C, aeval_X, algebraMap_int_eq, eq_intCast, Int.cast_natCast, map_natCast,
      sub_eq_zero] at hQx
    set z' : ChartRatioIndex r N → F := fun b => aeval (withInverses x) (chartRatioPolynomial S o ch i b) with hz'
    have hxi : x (some i.1, i.2) ≠ 0 := (hSSpec i hi).2
    have hChoiceNeAt : x (some i.1, ch i) ≠ 0 := hxChNeZero i hi
    have hNoneLtOne : w (z' none) < 1 := by
      have e : z' none = x (some i.1, i.2) / x (some i.1, ch i) := by simp [hz', chartRatioPolynomial, div_eq_mul_inv]
      rw [e, map_div₀]
      exact (div_lt_one (hpos _ hChoiceNeAt)).mpr (hch i (hSSpec i hi).1 hxi)
    have hAllLeOne : ∀ b, w (z' b) ≤ 1 := by
      rintro (_ | (l | k))
      · exact hNoneLtOne.le
      · have e : z' (some (.inl l)) = x (none, l) / x (none, o) := by simp [hz', chartRatioPolynomial, div_eq_mul_inv]
        rw [e, map_div₀]
        exact div_le_one_of_le₀ (hl l) (apply_nonneg w _)
      · by_cases hk : k ∈ S
        · have e : z' (some (.inr k)) =
              (x (some k.1, k.2) / x (some k.1, ch k)) / (x (some i.1, i.2) / x (some i.1, ch i)) := by
            simp only [hz', chartRatioPolynomial, if_pos hk, map_mul, aeval_ratio_poly]
            field_simp
          rw [e, map_div₀]
          exact div_le_one_of_le₀ (hmax k (by simpa [hT] using hk)) (apply_nonneg w _)
        · simp [hz', chartRatioPolynomial, hk]
    have hKeyIneq := finite_place_aeval_int_le_one w P z' hAllLeOne
    have hlt : w (chartDenominator G g : F) < 1 := by
      rw [hQx, map_mul]
      exact (mul_le_of_le_one_right (apply_nonneg w _) hKeyIneq).trans_lt hNoneLtOne
    rw [hw] at hlt
    exact lt_irrefl _ hlt

end ArithmeticResults.LogCotangent2
