/- Reading edition
Defines cutoff families of nilpotent digits and their tail Witt polynomials. In characteristic
p with a Witt character sequence, cancelling prefix factors gives exponentiality, shifted
coefficient bounds, evaluation at integer Witt points and control of the higher-weight errors.
-/

module
public import P.CoordinateModels.E.ExponentialWittFactorCoefficients
public import P.CoordinateModels.S.ScaledWeightPredicatesOnMonomials

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.CoordinateModels.WittPolynomials.GradedFamilies
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {c : ℕ → ℕ}
  {K A : Type} [Field K] [CharP K p] [CommRing A] [Algebra K A]

variable (p) in
structure CutoffDigitFamily (F : GradedSubmoduleFamily K A (CoordIndex dep → ℕ)) (D : ℕ) (n : CoordIndex dep → ℕ → A) : Prop where
  mem : ∀ β i, n β i ∈ F.G (· = Pi.single β (p ^ i))
  nil : ∀ β i, n β i ^ p ^ (β.1.2 + 1) = 0
  cut : ∀ β : CoordIndex dep, ∀ x ∈ F.G fun w => p ^ (D + β.1.2 + 1) ≤ w β, x = 0

omit [Fact p.Prime] in
theorem natCast_eq_zero_of_charP (K : Type) [Field K] [CharP K p] {A : Type} [CommRing A] [Algebra K A] : (p : A) = 0 := by
  rw [← map_natCast (algebraMap K A), CharP.cast_eq_zero, map_zero]

variable {F : GradedSubmoduleFamily K A (CoordIndex dep → ℕ)} {D : ℕ} {n : CoordIndex dep → ℕ → A}

omit [Fact p.Prime] [Fintype ι] [CharP K p] in
theorem CutoffDigitFamily.pow_mem_scaled_span (h : CutoffDigitFamily p F D n) (β : CoordIndex dep) (i s :
    ℕ) : n β i ^ s ∈ F.G (· = Pi.single β (s * p ^ i)) := by
  have := F.pow_mem_nsmul eq_isAdditiveRelation (h.mem β i) s
  rwa [← Pi.single_smul, smul_eq_mul] at this

omit [Fintype ι] [CharP K p] in
theorem CutoffDigitFamily.pow_eq_zero_of_le2 (h : CutoffDigitFamily p F D n) (β : CoordIndex dep) {i k :
    ℕ} (hi : D + β.1.2 + 1 ≤ k + i) :
    n β i ^ p ^ k = 0 := by
  refine h.cut β _ (F.mono ?_ (h.pow_mem_scaled_span β i _))
  rintro w rfl
  rw [Pi.single_eq_same, ← pow_add]
  exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos hi

variable (p c) in
def negPrefixExpProduct (D : ℕ) (n : CoordIndex dep → ℕ → A) (β : CoordIndex dep) (z : ℤ) : A :=
  ∏ i ∈ Finset.range D, wittCharacterSeries c (β.1.2 + 1) ((-z : ℤ) : WittVector p A) (n β i)

omit [Fintype ι] [CharP K p] in
theorem CutoffDigitFamily.negPrefixExpProduct_mem_weight_le (h : CutoffDigitFamily p F D n) (hc :
    IsWittCharacterSequence p c) (β : CoordIndex dep) (z : ℤ) :
    negPrefixExpProduct p c D n β z ∈ F.G fun w => w β ≤ 2 * p ^ (D + β.1.2) ∧ ∀ β' ≠ β, w β' = 0 := by
  have hR : IsAdditiveRelation fun (m : ℕ) (w : CoordIndex dep → ℕ) => w β ≤ m ∧ ∀ β' ≠ β, w β' = 0 :=
    ⟨⟨le_rfl, fun _ _ => rfl⟩, fun a b w w' h h' => ⟨add_le_add h.1 h'.1, fun β' hβ => by
      rw [Pi.add_apply, h.2 β' hβ, h'.2 β' hβ]⟩⟩
  refine F.mono (fun w hw => ⟨hw.1.trans (geom_sum_le_two_mul D β.1.2), hw.2⟩) (F.prod_mem2 hR _ fun i _ => ?_)
  refine truncExp_int_mem hc.zero (fun s => ?_) _ _
  by_cases hs : p ^ (β.1.2 + 1) ≤ s
  · rw [pow_eq_zero_of_le hs (h.nil β i)]
    exact zero_mem _
  · refine F.mono ?_ (h.pow_mem_scaled_span β i s)
    rintro w rfl
    exact ⟨by rw [Pi.single_eq_same]; exact Nat.mul_le_mul_right _ (not_le.1 hs).le,
      fun β' hβ => Pi.single_eq_of_ne hβ _⟩

omit [Fintype ι] in
theorem CutoffDigitFamily.prod_mul_negPrefix_eq_tail (h : CutoffDigitFamily p F D n) (hc :
    IsWittCharacterSequence p c) (β : CoordIndex dep) (z : ℤ) {M : ℕ}
    (hM : D + β.1.2 + 1 ≤ M) :
    (∏ i ∈ Finset.range M, wittCharacterSeries c (β.1.2 + 1) (z : WittVector p A) (n β i)) * negPrefixExpProduct p c D n β z =
      ∏ k ∈ Finset.range (β.1.2 + 1), wittCharacterSeries c (β.1.2 + 1) (z : WittVector p A) (n β (D + k)) := by
  have h1 : ∏ i ∈ Finset.range (D + (β.1.2 + 1)), wittCharacterSeries c (β.1.2 + 1) (z : WittVector p A) (n β i) =
      ∏ i ∈ Finset.range M, wittCharacterSeries c (β.1.2 + 1) (z : WittVector p A) (n β i) := by
    refine Finset.prod_subset (Finset.range_mono hM) fun i _ hi => ?_
    have h0 : n β i ^ p ^ 0 = 0 := h.pow_eq_zero_of_le2 β (by simp only [Finset.mem_range] at hi; omega)
    rw [pow_zero, pow_one] at h0
    rw [h0, truncExp_zero_arg hc.zero]
  rw [← h1, Finset.prod_range_add, mul_right_comm, negPrefixExpProduct, ← Finset.prod_mul_distrib, Finset.prod_eq_one, one_mul]
  intro i _
  rw [Int.cast_neg]
  exact truncExp_mul_neg hc (natCast_eq_zero_of_charP K) (h.nil β i) _

omit [Fintype ι] in
theorem CutoffDigitFamily.exists_poly_tail_prod_pow_p (h : CutoffDigitFamily p F D n) (hc :
    IsWittCharacterSequence p c) (β : CoordIndex dep) :
    ∃ f : Polynomial K, f.coeff 0 = 1 ∧ ∏ k ∈ Finset.range (β.1.2 + 1),
      wittCharacterSeries c (β.1.2 + 1) (((p : ℤ) ^ β.1.2 : ℤ) : WittVector p A) (n β (D + k)) =
        Polynomial.aeval (n β D ^ p ^ β.1.2) f := by
  refine ⟨∑ i ∈ Finset.range (p ^ (β.1.2 + 1)), (c i : Polynomial K) * Polynomial.X ^ i, ?_, ?_⟩
  · rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_finsetSum]
    simpa using sum_mul_zero_pow_eq_one (S := K) hc.zero (prime_pow_ne_zero (p := p) (β.1.2 + 1))
  · rw [Finset.prod_range_succ', Finset.prod_eq_one, one_mul, add_zero, truncExp_prime_pow_cast K hc.zero (Nat.lt_succ_self _)]
    · simp
    · intro k _
      rw [truncExp_prime_pow_cast K hc.zero (Nat.lt_succ_self _), h.pow_eq_zero_of_le2 β (by omega)]
      exact sum_mul_zero_pow_eq_one hc.zero (prime_pow_ne_zero _)

variable (p) in
def shift (D : ℕ) : WittMultiIndex dep →+ (CoordIndex dep → ℕ) where
  toFun s β := p ^ D * s β
  map_zero' := by ext; simp
  map_add' s s' := by ext; simp [mul_add]

variable (dep) in
def tailIndices : Finset (Σ _ : CoordIndex dep, ℕ) := Finset.univ.sigma fun β => Finset.range (β.1.2 + 1)

omit [DecidableEq ι] in
theorem mem_tailIndices_iff {a : Σ _ : CoordIndex dep, ℕ} : a ∈ tailIndices dep ↔ a.2 ≤ a.1.1.2 := by
  simp [tailIndices]

variable (p c) in
def tailWittPolynomial (D : ℕ) (n : CoordIndex dep → ℕ → A) : CoordPolynomial A dep :=
  ∏ a ∈ tailIndices dep, wittCharacterFactor p dep c a.1.1.1 (dep a.1.1.1 - 1 - a.2) (n a.1 (D + (a.1.1.2 - a.2)))

omit [Fact p.Prime] [Fintype ι] [CharP K p] in
theorem CutoffDigitFamily.shifted_digit_mem_single (h : CutoffDigitFamily p F D n) (β : CoordIndex dep) (e : ℕ) :
    n β (D + e) ∈ (F.comap2 (shift p D)).G (· = Finsupp.single β (p ^ e)) := by
  refine F.mono ?_ (h.mem β _)
  rintro w rfl
  refine ⟨_, rfl, funext fun γ => ?_⟩
  by_cases hγ : γ = β
  · simp [shift, hγ, pow_add]
  · simp [shift, hγ]

omit [Fintype ι] [CharP K p] in
theorem CutoffDigitFamily.tail_digit_mem_comap_weightEq (h : CutoffDigitFamily p F D n) (β : CoordIndex dep)
    {k : ℕ} (hk : k ≤ β.1.2) :
    n β (D + (β.1.2 - k)) ∈ (F.comap2 (shift p D)).G (BalancedDualWeights p (Pi.single β.1.1 (p ^ (dep β.1.1 - 1 - k)))) :=
  (F.comap2 _).mono (fun _ hs => hs ▸ balanced_single_pow β hk) (h.shifted_digit_mem_single β _)

omit [Fintype ι] [CharP K p] in
theorem CutoffDigitFamily.nil' (h : CutoffDigitFamily p F D n) (β : CoordIndex dep) (i : ℕ) : n β i ^ p ^ dep β.1.1 = 0 :=
  pow_eq_zero_of_le (Nat.pow_le_pow_right (Fact.out : p.Prime).pos β.2) (h.nil β i)

theorem CutoffDigitFamily.tailWittPolynomial_isExponential (h : CutoffDigitFamily p F D n) (hc :
    IsWittCharacterSequence p c) : IsWittExponential p (tailWittPolynomial p c D n) :=
  isExponential_prod _ fun a _ => isWittExponential_wittCharacterFactor hc (natCast_eq_zero_of_charP K) _ _ (h.nil' a.1 _)

theorem CutoffDigitFamily.coeffSpan_le_comap_shift (h : CutoffDigitFamily p F D n) (u : ι → ℕ) :
    coeffSpan p K (tailWittPolynomial p c D n) u ≤ (F.comap2 (shift p D)).G (BalancedDualWeights p u) := by
  have hg : (F.comap2 (shift p D)).weightedCoeffBound (fun I => BalancedDualWeights p (slotDegree p I)) (tailWittPolynomial p c D n) :=
    GradedSubmoduleFamily.weightedCoeffBound.finset_prod (additive_comp_slotDegree balanced_additive) _
      fun a ha => weightedCoeffBound_wittCharacterFactor (natCast_eq_zero_of_charP K) balanced_additive
          (h.tail_digit_mem_comap_weightEq a.1 (mem_tailIndices_iff.1 ha))
  refine Submodule.span_le.2 ?_
  rintro _ ⟨I, rfl, rfl⟩
  exact hg I

theorem CutoffDigitFamily.ev_integer_tailWittPolynomial (h : CutoffDigitFamily p F D n) (hc :
    IsWittCharacterSequence p c) (z : ι → ℤ) :
    ev A dep (integerWittPoint p A z) (tailWittPolynomial p c D n) =
      ∏ β : CoordIndex dep, ∏ k ∈ Finset.range (β.1.2 + 1), wittCharacterSeries c (β.1.2 + 1) (z β.1.1 :
          WittVector p A) (n β (D + k)) := by
  rw [tailWittPolynomial, map_prod, tailIndices, Finset.prod_sigma]
  refine Finset.prod_congr rfl fun β _ => ?_
  rw [← Finset.prod_range_reflect]
  refine Finset.prod_congr rfl fun k hk => ?_
  have e : β.1.2 - (β.1.2 + 1 - 1 - k) = k := by
    rw [Finset.mem_range] at hk
    omega
  rw [ev_integer_wittCharacterFactor (natCast_eq_zero_of_charP K), truncExp_stable_of_nilpotent hc.zero β.2 _ (h.nil β _), e]

theorem CutoffDigitFamily.linear_coeff_sub_digit_mem_higher (h : CutoffDigitFamily p F D n) (hc :
    IsWittCharacterSequence p c) (β : CoordIndex dep) (hl : 0 < dep β.1.1) :
    (tailWittPolynomial p c D n).coeff (Finsupp.single (coordIdx β.1.1 0 hl) (p ^ (dep β.1.1 - 1 - β.1.2))) - n β D ∈
      (F.comap2 (shift p D)).G (BalancedDegTwo p (Pi.single β.1.1 (p ^ (dep β.1.1 - 1 - β.1.2)))) := by
  classical
  have h1 := prod_wittCharacterFactor_coeff_sub_mem hc (natCast_eq_zero_of_charP K) balanced_additive balanced_add_degTwo
      (tailIndices dep) (L := fun a => a.1.1.1)
    (e := fun a => dep a.1.1.1 - 1 - a.2) (ν := fun a => n a.1 (D + (a.1.1.2 - a.2)))
    (fun a ha => h.tail_digit_mem_comap_weightEq a.1 (mem_tailIndices_iff.1 ha)) (fun a _ => h.nil' a.1 _) hl (dep β.1.1 - 1 - β.1.2)
  have hm : (⟨β, β.1.2⟩ : Σ _ : CoordIndex dep, ℕ) ∈ tailIndices dep := mem_tailIndices_iff.2 le_rfl
  rw [← Finset.add_sum_erase _ _ hm, ite_eq_left ⟨rfl, rfl⟩, Nat.sub_self, add_zero, ← sub_sub] at h1
  refine (Submodule.sub_mem_iff_left _ (Submodule.sum_mem _ ?_)).1 h1
  rintro ⟨γ, k⟩ ha
  obtain ⟨hNeErased, ha⟩ := Finset.mem_erase.1 ha
  have hk : k ≤ γ.1.2 := mem_tailIndices_iff.1 ha
  split_ifs with he
  swap
  · exact zero_mem _
  obtain ⟨he, hDepthOffsetEq⟩ : γ.1.1 = β.1.1 ∧ dep γ.1.1 - 1 - k = dep β.1.1 - 1 - β.1.2 := he
  have hγ := γ.2
  have hβ := β.2
  have hd : dep γ.1.1 = dep β.1.1 := by rw [he]
  have hKEqBetaIndex : k = β.1.2 := by omega
  have hlt : γ.1.2 - k ≠ 0 := fun e0 => hNeErased (by
    have : γ = β := Subtype.ext (Prod.ext he (by omega))
    rw [this, hKEqBetaIndex])
  refine (F.comap2 _).mono ?_ (h.shifted_digit_mem_single γ _)
  rintro s rfl
  refine ⟨by rw [← hDepthOffsetEq, ← he]; exact balanced_single_pow γ hk, ?_⟩
  rw [Finsupp.degree_single]
  exact Nat.one_lt_pow hlt (Fact.out : p.Prime).one_lt

end AuxiliaryTheory.CoordinateModels.WittPolynomials.GradedFamilies
