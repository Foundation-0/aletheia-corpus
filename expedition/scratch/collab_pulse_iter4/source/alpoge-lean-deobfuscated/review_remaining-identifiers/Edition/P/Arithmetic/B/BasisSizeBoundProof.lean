/- Reading edition
Bounds sizes of divisorial form values relative to the coordinates and compares the
resulting growth budget with the shifted growth function to establish the basis size
bound.
-/

module
public import P.Arithmetic.S.ShiftChainIterationAndJacobianBounds
public import P.Arithmetic.B.BasisElementSizeBound

@[expose] public section

noncomputable section
namespace ArithmeticCore.EffectiveTranscendence
open StatementData NumberField Height MvPolynomial Module ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Main7 ArithmeticCore.Complete2 ArithmeticCore.EffectiveHeights Real
open ArithmeticCore.V.Vojta.PolynomialBoundProperties
open ArithmeticCore.EffectiveHeights.LiftedPairHeightBounds (alg_of_size_mono2 val_eq_phi_of_mem23 val_mul_of_mem aeval_mem_and_val_eq5)
open ArithmeticCore.ProofSteps.BasisSizeBound (det_coordinates_eq pos_log_sum_eq_height log_height_one_le_log_height)

namespace BasisSizeBound

theorem add_mul_le_growth {a : ℕ} {G : ℕ → ℕ} (hG : ShiftChainCondition a G) {g m n : ℕ} (hm : m ≤ g) (hn : n ≤ a) :
    g + m * (n * 1) ≤ G g := by
  have h₁ : g + m * (n * 1) ≤ (a + g + 2) * (a + g + 2) := by
    have h₀ := Nat.mul_le_mul hm hn
    have h₃ : (g + 1) * (a + 1) ≤ (a + g + 2) * (a + g + 2) := Nat.mul_le_mul (by omega) (by omega)
    rw [show (g + 1) * (a + 1) = g * a + g + a + 1 by ring] at h₃
    rw [mul_one]
    omega
  have h₂ : (a + g + 2) * (a + g + 2) ≤ (a + g + 2) ^ 4 := by
    rw [← pow_two]
    exact Nat.pow_le_pow_right (by omega) (by norm_num)
  exact h₁.trans (h₂.trans (hG.pow_four_le g))

theorem quotient_size_of_basis {a : ℕ} {G : ℕ → ℕ} (hG : ShiftChainCondition a G) {g m k r : ℕ} {P : Pair}
    {T : Fin P.n → Fin (P.M + 1)} {f : Fin r → P.K} (hT : IsBoundedCoordinateBasis a P T) (hf : FormsBounded2 g P T m k f)
    (hD : ExplicitBoundsAndTwoVarietyInputs.IsAdmissiblePair2 P T) (i : Fin r) : QuotOfSize2 (G g) P.x (f i) := by
  obtain ⟨p, q, hp, hq, hCoprime31, hpq⟩ := hf.2.2 i
  have hMono : Bounded2 (P.n * 1) (∏ l, (X (T l) : MvPolynomial (Fin (P.M + 1)) ℤ)) := by
    have := bounded_prod17 Finset.univ (fun l => (X (T l) : MvPolynomial (Fin (P.M + 1)) ℤ))
      fun l _ => bounded_X (T l)
    rwa [Finset.card_univ, Fintype.card_fin] at this
  have hden := bounded_mul44 hq (bounded_pow hMono m)
  have hs : g + m * (P.n * 1) ≤ G g := add_mul_le_growth hG (by have := hf.2.1; omega) hT.2.1
  have hx0 : ∏ l, P.x (T l) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun l _ => P.x_ne (T l)
  refine ⟨p, q * (∏ l, X (T l)) ^ m, polynomial_bound_mono (hs.trans' (by omega)) hp, polynomial_bound_mono hs hden, ?_, ?_⟩
  · simp only [map_mul, map_pow, map_prod, aeval_X]
    exact mul_ne_zero hCoprime31 (pow_ne_zero _ hx0)
  · simp only [map_mul, map_pow, map_prod, aeval_X]
    rw [← hpq, det_coordinates_eq hD, inv_pow, div_inv_eq_mul]
    ring

theorem basis_size_le_forward_growth {a : ℕ} {G G' : ℕ → ℕ} (hS : ForwardStep a G G') {g m k r M n : ℕ} (hr : m + k + r ≤ g)
    (hn : n ≤ a) (hM : M + 1 ≤ a) : r * G (G g) * (M + 1) + 2 * m * n ≤ G' g := by
  have hG := hS.1
  have up : ∀ {x i j}, x ≤ G^[i] g → i ≤ j → x ≤ a + G^[j] g := fun hx hij =>
    (hx.trans (hG.iterate_mono_in_count hij le_rfl)).trans (Nat.le_add_left _ _)
  have hg : ∀ i, g ≤ G^[i] g := fun i => hG.le_growth_iterate i g
  have h1 : 2 ≤ G^[1] g := by have := hG.val_add_le g; simp only [Function.iterate_one]; omega
  have a1 : 4 * (r * G^[2] g + r + G^[2] g + 1) ≤ G^[3] g :=
    hG.arithmetic_bounds_le_next_iterate (up ((by omega : r ≤ g).trans (hg 2)) le_rfl) (Nat.le_add_left _ _)
  have hR2Le : r * G^[2] g ≤ G^[3] g := by omega
  have a2 : 4 * (r * G^[2] g * (M + 1) + r * G^[2] g + (M + 1) + 1) ≤ G^[4] g :=
    hG.arithmetic_bounds_le_next_iterate (up hR2Le le_rfl) (by omega)
  have a2' : r * G^[2] g * (M + 1) ≤ G^[4] g := by omega
  have hM2Le : 4 * (2 * m + 2 + m + 1) ≤ G^[2] g :=
    hG.arithmetic_bounds_le_next_iterate (up h1 le_rfl) (up ((by omega : m ≤ g).trans (hg 1)) le_rfl)
  have hTwoMLe : 2 * m ≤ G^[2] g := by omega
  have hMNLe : 4 * (2 * m * n + 2 * m + n + 1) ≤ G^[4] g := hG.arithmetic_bounds_le_next_iterate (up hTwoMLe (by norm_num)) (by omega)
  have hTwoMNLe : 2 * m * n ≤ G^[4] g := by omega
  have c1 : 4 * (r * G^[2] g * (M + 1) * (2 * m * n) + r * G^[2] g * (M + 1) + 2 * m * n + 1) ≤ G^[5] g :=
    hG.arithmetic_bounds_le_next_iterate (up a2' le_rfl) (up hTwoMNLe le_rfl)
  have hSumLe : r * G^[2] g * (M + 1) + 2 * m * n ≤ G^[5] g := by omega
  exact hSumLe.trans (hS.le (by norm_num) le_rfl)

end BasisSizeBound

open BasisSizeBound in
theorem basis_size_bound : EffectiveTranscendence.BasisSizeBound := by
  intro hPL a G G' hS g P T m k r f hT hf hD
  have hG := hS.1
  have hP := hf.1
  have hIterLeG : ∀ j, j ≤ 99 → G^[j] g ≤ G' g := fun j hj => hS.le hj le_rfl
  have hg' : g ≤ G' g := by simpa using hIterLeG 0 (by norm_num)
  have hGGLe : G (G g) ≤ G' g := hIterLeG 2 (by norm_num)
  have hGLe : g ≤ G g := by simpa using hG.le_growth_iterate 1 g
  have law := hG.field P.K P.n (P.x ∘ T) hT.1 hT.2.1
  have hxE : ∀ b, AlgOfSize2 (G g) (P.x ∘ T) (P.x b) := fun b => alg_of_size_mono2 hGLe (hP.2.2.1 b)
  have hcard : Fintype.card (Fin (P.M + 1)) ≤ (a + 2) ^ 2 := by
    rw [Fintype.card_fin]
    have := hT.2.2
    exact (by omega : P.M + 1 ≤ a + 2).trans (Nat.le_self_pow (by norm_num) _)
  have hTransfer : ∀ x, QuotOfSize2 (G g) P.x x → AlgOfSize2 (G (G g)) (P.x ∘ T) x :=
    fun x hx => law.quot (G g) (Fin (P.M + 1)) P.x x hcard hxE hx
  have halg : ∀ i, AlgOfSize2 (G' g) (P.x ∘ T) (f i) :=
    fun i => alg_of_size_mono2 hGGLe (hTransfer _ (quotient_size_of_basis hG hT hf hD i))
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
    obtain ⟨p, q, hp, hq, hCoprime31, hpq⟩ := quotient_size_of_basis hG hT hf hD i
    obtain ⟨hQMem, hqv⟩ := aeval_mem_and_val_eq5 z P.x hxz q
    obtain ⟨-, hPVal⟩ := aeval_mem_and_val_eq5 z P.x hxz p
    have hinv : QuotOfSize2 (G g) P.x (aeval P.x q)⁻¹ :=
      ⟨1, q, hOneBound, hq, hCoprime31, by rw [map_one, mul_inv_cancel₀ hCoprime31]⟩
    have hInvMem : (aeval P.x q)⁻¹ ∈ z.A := hz _ (alg_of_size_mono2 hGGLe (hTransfer _ hinv))
    have hfA : f i ∈ z.A := hz _ (halg i)
    have hValNeZero : z.val (aeval P.x q) ≠ 0 := by
      intro h0
      have := val_mul_of_mem z hQMem hInvMem
      rw [mul_inv_cancel₀ hCoprime31, hValOne, h0, zero_mul] at this
      exact one_ne_zero this
    refine ⟨p, q, hp, hq, by rwa [← hqv], ?_⟩
    rw [← hqv, ← hPVal, ← val_mul_of_mem z hQMem hfA, hpq]
  set H := logHeight (z.val ∘ P.x)
  have hH : 0 ≤ H := logHeight_nonneg _
  have hx1 : ∀ l, logHeight₁ (z.val (P.x l)) ≤ H := fun l => log_height_one_le_log_height (z.val ∘ P.x) hy0 l
  set d : ℝ := ((finrank ℚ F : ℕ) : ℝ) with hdDef2
  set A : ℝ := ((G (G g) : ℕ) : ℝ) with hGDef6
  have hA : 0 ≤ A := Nat.cast_nonneg _
  have hf1 : ∀ i, logHeight₁ (z.val (f i)) ≤ A * (P.M + 1) * (d + H) := by
    intro i
    have h := hG.height (G g) F (Fin (P.M + 1)) (fun l => z.val (P.x l)) (z.val (f i)) (hquot i)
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
  have hF : ∑ i, logHeight₁ (z.val (f i)) ≤ r * (A * (P.M + 1) * (d + H)) := by
    calc ∑ i, logHeight₁ (z.val (f i)) ≤ ∑ _i : Fin r, A * (P.M + 1) * (d + H) := Finset.sum_le_sum fun i _ => hf1 i
      _ = r * (A * (P.M + 1) * (d + H)) := by simp
  have hX : ∑ l, logHeight₁ (z.val (P.x (T l))) ≤ P.n * H := by
    calc ∑ l, logHeight₁ (z.val (P.x (T l))) ≤ ∑ _l : Fin P.n, H := Finset.sum_le_sum fun l _ => hx1 (T l)
      _ = P.n * H := by simp
  have hBoundLe : r * G (G g) * (P.M + 1) + 2 * m * P.n ≤ G' g := basis_size_le_forward_growth hS hf.2.1 hT.2.1 hT.2.2
  have hC : (r : ℝ) * A * (P.M + 1) + 2 * m * P.n ≤ G' g := by rw [hGDef6]; exact_mod_cast hBoundLe
  have hDHNonneg : 0 ≤ d + H := by linarith
  have hm0 : (0 : ℝ) ≤ 2 * m := by positivity
  have hTwoMNNonneg : (0 : ℝ) ≤ 2 * m * P.n := by positivity
  calc (∑ i, logHeight₁ (z.val (f i)) + 2 * m * ∑ l, logHeight₁ (z.val (P.x (T l))))
      ≤ r * (A * (P.M + 1) * (d + H)) + 2 * m * (P.n * H) := add_le_add hF (mul_le_mul_of_nonneg_left hX hm0)
    _ ≤ ((r : ℝ) * A * (P.M + 1) + 2 * m * P.n) * (d + H) := by nlinarith [mul_nonneg hTwoMNNonneg hd.le]
    _ ≤ G' g * (d + H) := mul_le_mul_of_nonneg_right hC hDHNonneg

end ArithmeticCore.EffectiveTranscendence
