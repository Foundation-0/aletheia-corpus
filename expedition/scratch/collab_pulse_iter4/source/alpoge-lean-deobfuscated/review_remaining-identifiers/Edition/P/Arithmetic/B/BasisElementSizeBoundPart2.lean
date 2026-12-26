/- Reading edition
Computes the derivative determinant of the coordinate family, compares naive and local
logarithmic heights, and proves size bounds for basis elements in terms of the growth
function.
-/

module
public import P.Arithmetic.U.UnitStepAndHeightInequalities
public import P.Arithmetic.P.PairHeightTransferPreliminaries
public import P.Vojta.P.PolynomialNormAndCoefficientBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.ProofSteps
open StatementData NumberField Height MvPolynomial Module ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Main7 ArithmeticCore.Complete2 ArithmeticCore.EffectiveHeights Real
open ArithmeticCore.V.Vojta.PolynomialBoundProperties
open ArithmeticCore.EffectiveHeights.LiftedPairHeightBounds (alg_of_size_mono2 quot_of_size_mono val_eq_phi_of_mem23 val_mul_of_mem aeval_mem_and_val_eq5 add_two_le_growth
  iterate_mono_in_count arithmetic_bounds_le_next_iterate)

namespace BasisSizeBound

theorem det_coordinates_eq {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (hD : ExplicitBoundsAndTwoVarietyInputs.IsAdmissiblePair2 P T) :
    P.logJacobian2 (P.x ∘ T) = (∏ l, P.x (T l))⁻¹ := by
  have h : (Matrix.of fun i j => P.basisOfQDerivations j ((P.x ∘ T) i) / (P.x ∘ T) i) =
      Matrix.diagonal fun i => (P.x (T i))⁻¹ := by
    ext i j
    simp only [Matrix.of_apply, Function.comp_apply, hD i j, Matrix.diagonal_apply]
    split_ifs <;> simp
  rw [Pair.logJacobian2, h, Matrix.det_diagonal, Finset.prod_inv_distrib]

theorem n_le_M_succ {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (hP : PairBounded2 g P T) : P.n ≤ P.M + 1 := by
  have hinj : Function.Injective T := hP.2.1.injective.of_comp
  simpa using Fintype.card_le_of_injective T hinj

theorem add_mul_le_growth {G : ℕ → ℕ} (hG : Good G) {g m n : ℕ} (hm : m ≤ g) (hn : n ≤ g + 1) : g + m * (n * 1) ≤ G g := by
  have h1 : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 := hG.2 g
  have h3 : m * (n * 1) ≤ g * (g + 1) := by rw [mul_one]; exact Nat.mul_le_mul hm hn
  nlinarith

theorem quotient_size_of_basis {G : ℕ → ℕ} (hG : Good G) {g m k N : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)}
    {f : Fin N → P.K} (hf : FormsBounded2 g P T m k f) (hD : ExplicitBoundsAndTwoVarietyInputs.IsAdmissiblePair2 P T) (i : Fin N) :
    QuotOfSize2 (G g) P.x (f i) := by
  obtain ⟨a, b, ha, hb, hPair11, hab⟩ := hf.2.2 i
  have hProdXBound : Bounded2 (P.n * 1) (∏ l, (X (T l) : MvPolynomial (Fin (P.M + 1)) ℤ)) := by
    have := bounded_prod17 Finset.univ (fun l => (X (T l) : MvPolynomial (Fin (P.M + 1)) ℤ))
      fun l _ => bounded_X (T l)
    rwa [Finset.card_univ, Fintype.card_fin] at this
  have hden := bounded_mul44 hb (bounded_pow hProdXBound m)
  have hs : g + m * (P.n * 1) ≤ G g := add_mul_le_growth hG (by have := hf.2.1; omega)
    (by have := n_le_M_succ hf.1; have := hf.1.1; omega)
  have hx0 : ∏ l, P.x (T l) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun l _ => P.x_ne (T l)
  refine ⟨a, b * (∏ l, X (T l)) ^ m, polynomial_bound_mono (hs.trans' (by omega)) ha, polynomial_bound_mono hs hden, ?_, ?_⟩
  · simp only [map_mul, map_pow, map_prod, aeval_X]
    exact mul_ne_zero hPair11 (pow_ne_zero _ hx0)
  · simp only [map_mul, map_pow, map_prod, aeval_X]
    rw [← hab, det_coordinates_eq hD, inv_pow, div_inv_eq_mul]
    ring

theorem pos_log_sum_eq_height (hPL : ProductFormulaProperties) {F : Type} [Field F] [NumberField F] (a : F) :
    (Function.support fun w : IndexSet F => log⁺ (w.norm a)).Finite ∧
      ∑ᶠ w : IndexSet F, log⁺ (w.norm a) = logHeight₁ a := by
  obtain ⟨hn, -, hProductSqBound, -, hLogHeightSum⟩ := hPL F
  have h1 : ∀ w : IndexSet F, w.norm 1 = 1 := by
    intro w; cases w <;> simp [IndexSet.norm]
  refine ⟨?_, ?_⟩
  · by_cases ha : a = 0
    · subst ha
      convert Set.finite_empty
      ext w
      simp [((hn w 0 0).2.2.2.1).mpr rfl]
    · refine (hProductSqBound a ha).1.subset fun w hw => ?_
      intro h
      exact hw (by simp [show w.norm a = 1 from h])
  · have hNonzero : (![a, 1] : Fin 2 → F) ≠ 0 := fun h => one_ne_zero (congrFun h 1)
    rw [logHeight₁_eq_logHeight, hLogHeightSum (Fin 2) ![a, 1] hNonzero]
    refine finsum_congr fun w => ?_
    have hsup : (⨆ i : Fin 2, w.norm (![a, 1] i)) = max 1 (w.norm a) := by
      apply le_antisymm
      · exact ciSup_le fun i => by fin_cases i <;> simp [h1]
      · exact max_le (Finite.le_ciSup_of_le 1 (by simp [h1])) (Finite.le_ciSup_of_le 0 (by simp))
    rw [hsup, posLog_eq_log_max_one ((hn w a a).2.2.1)]

theorem log_height_one_le_log_height {F : Type} [Field F] [NumberField F] {M : ℕ} (y : Fin (M + 1) → F) (hy : y 0 = 1)
    (l : Fin (M + 1)) : logHeight₁ (y l) ≤ logHeight y := by
  have h : (![y l, 1] : Fin 2 → F) = y ∘ ![l, 0] := by
    ext i; fin_cases i <;> simp [hy]
  rw [logHeight₁_eq_logHeight, h]
  exact logHeight_comp_le _ _

end BasisSizeBound

open BasisSizeBound in
theorem basis_size_bound : BasisSizeBound := by
  intro hPL G G' hL hS hQ g P T m k N f hf hD
  have hG := hL.1
  have hP := hf.1
  have hIterLe : ∀ j, j ≤ 99 → G^[j] g ≤ G' g := fun j hj => (iterate_mono_in_count hG hj g).trans (hL.2 g)
  have hg' : g ≤ G' g := by simpa using hIterLe 0 (by norm_num)
  have hGGLe : G (G g) ≤ G' g := by simpa using hIterLe 2 (by norm_num)
  have hgLeG : g ≤ G g := (Nat.le_add_right g 2).trans (add_two_le_growth hG g)
  let E : IndependentParameterField := ⟨P.K, Fin P.n, P.x ∘ T, hP.2.1⟩
  have hxE : ∀ b, AlgOfSize2 (G g) (P.x ∘ T) (P.x b) := fun b => alg_of_size_mono2 hgLeG (hP.2.2.1 b)
  have hTransfer : ∀ x, QuotOfSize2 (G g) P.x x → AlgOfSize2 (G (G g)) (P.x ∘ T) x :=
    fun x hx => (hS.2.1 E (G g) (Fin (P.M + 1))).1 P.x x hxE hx
  have halg : ∀ i, AlgOfSize2 (G' g) (P.x ∘ T) (f i) :=
    fun i => alg_of_size_mono2 hGGLe (hTransfer _ (quotient_size_of_basis hG hf hD i))
  refine ⟨halg, ?_⟩
  intro F _ _ z hz c
  have hc : ∀ w, c w = ∑ i, log⁺ (w.norm (z.val (f i))) + 2 * m * ∑ l, log⁺ (w.norm (z.val (P.x (T l)))) :=
    fun w => rfl
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hxz : ∀ b, P.x b ∈ z.A := fun b => hz _ (alg_of_size_mono2 hg' (hP.2.2.1 b))
  have hValOne : z.val 1 = 1 := by rw [val_eq_phi_of_mem23 z z.A.one_mem]; exact map_one z.φ
  have hy0 : z.val (P.x 0) = 1 := by rw [P.x_zero, hValOne]
  have hOneBound : Bounded2 (G g) (1 : MvPolynomial (Fin (P.M + 1)) ℤ) := by
    have := bounded_c_of_nat_abs_le (σ := Fin (P.M + 1)) (g := G g) (m := 1) (by simpa using Nat.one_le_two_pow)
    simpa using this
  have hquot : ∀ i, QuotOfSize2 (G g) (fun l => z.val (P.x l)) (z.val (f i)) := by
    intro i
    obtain ⟨a, b, ha, hb, hPair11, hab⟩ := quotient_size_of_basis hG hf hD i
    obtain ⟨hbMem, hbv⟩ := aeval_mem_and_val_eq5 z P.x hxz b
    obtain ⟨-, hav⟩ := aeval_mem_and_val_eq5 z P.x hxz a
    have hinv : QuotOfSize2 (G g) P.x (aeval P.x b)⁻¹ :=
      ⟨1, b, hOneBound, hb, hPair11, by rw [map_one, mul_inv_cancel₀ hPair11]⟩
    have hInvMem : (aeval P.x b)⁻¹ ∈ z.A := hz _ (alg_of_size_mono2 hGGLe (hTransfer _ hinv))
    have hfA : f i ∈ z.A := hz _ (halg i)
    have hNonzero : z.val (aeval P.x b) ≠ 0 := by
      intro h0
      have := val_mul_of_mem z hbMem hInvMem
      rw [mul_inv_cancel₀ hPair11, hValOne, h0, zero_mul] at this
      exact one_ne_zero this
    refine ⟨a, b, ha, hb, by rwa [← hbv], ?_⟩
    rw [← hbv, ← hav, ← val_mul_of_mem z hbMem hfA, hab]
  set H := logHeight (z.val ∘ P.x)
  have hH : 0 ≤ H := logHeight_nonneg _
  have hx1 : ∀ l, logHeight₁ (z.val (P.x l)) ≤ H := fun l => log_height_one_le_log_height (z.val ∘ P.x) hy0 l
  set d : ℝ := ((finrank ℚ F : ℕ) : ℝ) with hdDef2
  set A : ℝ := ((G (G g) : ℕ) : ℝ) with hGDef6
  have hA : 0 ≤ A := Nat.cast_nonneg _
  have hf1 : ∀ i, logHeight₁ (z.val (f i)) ≤ A * (P.M + 1) * (d + H) := by
    intro i
    have h := hQ (G g) F (Fin (P.M + 1)) (fun l => z.val (P.x l)) (z.val (f i)) (hquot i)
    simp only [show ∀ y : F, ht y = logHeight₁ y / finrank ℚ F from fun _ => rfl] at h
    rw [← hdDef2, ← hGDef6] at h
    have hsum : (∑ l, logHeight₁ (z.val (P.x l)) / d) * d ≤ (P.M + 1) * H := by
      rw [← Finset.sum_div, div_mul_cancel₀ _ hd.ne']
      calc ∑ l, logHeight₁ (z.val (P.x l)) ≤ ∑ _l : Fin (P.M + 1), H := Finset.sum_le_sum fun l _ => hx1 l
        _ = (P.M + 1) * H := by simp
    have h2 := mul_le_mul_of_nonneg_left h hd.le
    rw [mul_div_cancel₀ _ hd.ne'] at h2
    have h3 := mul_le_mul_of_nonneg_left hsum hA
    have hM : (1 : ℝ) ≤ P.M + 1 := by linarith [(Nat.cast_nonneg P.M : (0 : ℝ) ≤ P.M)]
    have h4 := mul_le_mul_of_nonneg_left hM (mul_nonneg hA hd.le)
    nlinarith
  have hfHeight := fun i => pos_log_sum_eq_height hPL (z.val (f i))
  have hxHeight := fun l => pos_log_sum_eq_height hPL (z.val (P.x (T l)))
  let S : Set (IndexSet F) := (⋃ i, Function.support fun w : IndexSet F => log⁺ (w.norm (z.val (f i)))) ∪
    ⋃ l, Function.support fun w : IndexSet F => log⁺ (w.norm (z.val (P.x (T l))))
  have hSFinite : S.Finite := (Set.finite_iUnion fun i => (hfHeight i).1).union (Set.finite_iUnion fun l => (hxHeight l).1)
  have hSuppC : Function.support c ⊆ S := by
    intro w hw
    by_contra hwAux4
    apply hw
    simp only [S, Set.mem_union, Set.mem_iUnion, Function.mem_support, not_or, not_exists, not_not] at hwAux4
    rw [hc w]
    simp [hwAux4.1, hwAux4.2]
  refine ⟨hSFinite.subset hSuppC, ?_⟩
  have hfSupp : ∀ i, (Function.support fun w : IndexSet F => log⁺ (w.norm (z.val (f i)))) ⊆ ↑hSFinite.toFinset := by
    intro i; rw [Set.Finite.coe_toFinset]
    intro w hw; exact Or.inl (Set.mem_iUnion.mpr ⟨i, hw⟩)
  have hxSupp : ∀ l, (Function.support fun w : IndexSet F => log⁺ (w.norm (z.val (P.x (T l))))) ⊆ ↑hSFinite.toFinset := by
    intro l; rw [Set.Finite.coe_toFinset]
    intro w hw; exact Or.inr (Set.mem_iUnion.mpr ⟨l, hw⟩)
  have hSuppFin : Function.support c ⊆ ↑hSFinite.toFinset := by rw [Set.Finite.coe_toFinset]; exact hSuppC
  have s1 : ∑ w ∈ hSFinite.toFinset, ∑ i, log⁺ (w.norm (z.val (f i))) = ∑ i, logHeight₁ (z.val (f i)) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => by rw [← (hfHeight i).2, finsum_eq_sum_of_support_subset _ (hfSupp i)]
  have s2 : ∑ w ∈ hSFinite.toFinset, ∑ l, log⁺ (w.norm (z.val (P.x (T l)))) =
      ∑ l, logHeight₁ (z.val (P.x (T l))) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => by rw [← (hxHeight l).2, finsum_eq_sum_of_support_subset _ (hxSupp l)]
  have hsplit : ∑ᶠ w, c w = ∑ i, logHeight₁ (z.val (f i)) + 2 * m * ∑ l, logHeight₁ (z.val (P.x (T l))) := by
    rw [finsum_eq_sum_of_support_subset c hSuppFin, ← s1, ← s2, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [hsplit]
  have hF : ∑ i, logHeight₁ (z.val (f i)) ≤ N * (A * (P.M + 1) * (d + H)) := by
    calc ∑ i, logHeight₁ (z.val (f i)) ≤ ∑ _i : Fin N, A * (P.M + 1) * (d + H) := Finset.sum_le_sum fun i _ => hf1 i
      _ = N * (A * (P.M + 1) * (d + H)) := by simp
  have hX : ∑ l, logHeight₁ (z.val (P.x (T l))) ≤ P.n * H := by
    calc ∑ l, logHeight₁ (z.val (P.x (T l))) ≤ ∑ _l : Fin P.n, H := Finset.sum_le_sum fun l _ => hx1 (T l)
      _ = P.n * H := by simp
  have hn := n_le_M_succ hP
  have hM : P.M ≤ g := by have := hP.1; omega
  have hN : m + k + N ≤ g := hf.2.1
  have h2 : ∀ x, x ≤ g + 2 → x ≤ G^[2] g := fun x hx =>
    hx.trans ((add_two_le_growth hG g).trans (iterate_mono_in_count hG (by norm_num : 1 ≤ 2) g))
  have hA2 : G (G g) ≤ G^[2] g := le_of_eq rfl
  have a1 := (arithmetic_bounds_le_next_iterate hG (h2 N (by omega)) hA2).2
  have a2 := (arithmetic_bounds_le_next_iterate hG a1 ((h2 (P.M + 1) (by omega)).trans (iterate_mono_in_count hG (by norm_num) g))).2
  have hBoundSmall := (arithmetic_bounds_le_next_iterate hG (h2 2 (by omega)) (h2 m (by omega))).2
  have hBoundN := (arithmetic_bounds_le_next_iterate hG hBoundSmall ((h2 P.n (by omega)).trans (iterate_mono_in_count hG (by norm_num) g))).2
  have c1 := (arithmetic_bounds_le_next_iterate hG a2 hBoundN).1
  have hSizeLe : N * G (G g) * (P.M + 1) + 2 * m * P.n ≤ G' g := c1.trans (hIterLe 5 (by norm_num))
  have hC : (N : ℝ) * A * (P.M + 1) + 2 * m * P.n ≤ G' g := by rw [hGDef6]; exact_mod_cast hSizeLe
  have hDHNonneg : 0 ≤ d + H := by linarith
  have hm0 : (0 : ℝ) ≤ 2 * m := by positivity
  have hTwoMNNonneg : (0 : ℝ) ≤ 2 * m * P.n := by positivity
  calc (∑ i, logHeight₁ (z.val (f i)) + 2 * m * ∑ l, logHeight₁ (z.val (P.x (T l))))
      ≤ N * (A * (P.M + 1) * (d + H)) + 2 * m * (P.n * H) := add_le_add hF (mul_le_mul_of_nonneg_left hX hm0)
    _ ≤ ((N : ℝ) * A * (P.M + 1) + 2 * m * P.n) * (d + H) := by nlinarith [mul_nonneg hTwoMNNonneg hd.le]
    _ ≤ G' g * (d + H) := mul_le_mul_of_nonneg_right hC hDHNonneg

end ArithmeticCore.ProofSteps
