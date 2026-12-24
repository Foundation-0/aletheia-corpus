/- Reading edition
Collects arithmetic facts for the endpoint cut weight and size function, monotonicity of
smallness and germ predicates, compatibility of evaluation with ring operations, and
closure under addition, negation and subtraction.
-/

module
public import P.Vojta.G.GermSizeAndExtensionStatements
public import P.Arithmetic.S.SmallPolynomialClosureEstimates

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly
open MvPolynomial Matrix
open ArithmeticCore.UniformSelection.PolyNorms (Small2 SmallPolynomialProperties coeffNatAbsSum5)
open Fintype (card)

theorem size_mono10 {L L' : ℕ} (h : L ≤ L') : size L ≤ size L' :=
  Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

theorem size_pos (L : ℕ) : 0 < size L := by unfold size; positivity

theorem two_le_size3 (L : ℕ) : 2 ≤ size L := by
  unfold size
  calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ 2 ^ L := Nat.pow_le_pow_right (by norm_num) Nat.one_le_two_pow

theorem two_pow_two_pow_le_size {a L : ℕ} (h : a ≤ L) : 2 ^ 2 ^ a ≤ size L := size_mono10 h

theorem le_two_pow_of_le2 {n a : ℕ} (h : n ≤ a) : n ≤ 2 ^ a := h.trans Nat.lt_two_pow_self.le

theorem le_size (L : ℕ) : L ≤ size L :=
  (le_two_pow_of_le2 le_rfl).trans (le_two_pow_of_le2 le_rfl)

@[simp] theorem endpointCutWeight_zero (a : ℕ) : endpointCutWeight a 0 = 1 := by simp [endpointCutWeight]

theorem endpointCutWeight_succ (a k : ℕ) : endpointCutWeight a (k + 1) = 1000 * (a + 1) * endpointCutWeight a k := by
  simp only [endpointCutWeight, pow_succ]; ring

theorem endpointCutWeight_add (a k k' : ℕ) : endpointCutWeight a (k + k') = endpointCutWeight a k * endpointCutWeight a k' := by
  simp only [endpointCutWeight, pow_add]

theorem endpointCutWeight_pos (a k : ℕ) : 0 < endpointCutWeight a k := by unfold endpointCutWeight; positivity

theorem endpointCutWeight_mono_right (a : ℕ) {k k' : ℕ} (h : k ≤ k') : endpointCutWeight a k ≤ endpointCutWeight a k' :=
  Nat.pow_le_pow_right (by omega) h

theorem endpointCutWeight_mono_left {a a' : ℕ} (k : ℕ) (h : a ≤ a') : endpointCutWeight a k ≤ endpointCutWeight a' k :=
  Nat.pow_le_pow_left (by omega) k

theorem endpointCutWeight_mono {a a' k k' : ℕ} (ha : a ≤ a') (hk : k ≤ k') : endpointCutWeight a k ≤ endpointCutWeight a' k' :=
  (endpointCutWeight_mono_left k ha).trans (endpointCutWeight_mono_right a' hk)

theorem lt_endpointCutWeight_one (a : ℕ) : a < endpointCutWeight a 1 := by simp [endpointCutWeight]; omega

theorem lt_endpointCutWeight {a k : ℕ} (hk : 0 < k) : a < endpointCutWeight a k :=
  (lt_endpointCutWeight_one a).trans_le (endpointCutWeight_mono_right a hk)

theorem two_mul_endpointCutWeight_le_succ (a k : ℕ) : 2 * endpointCutWeight a k ≤ endpointCutWeight a (k + 1) := by
  rw [endpointCutWeight_succ]; exact Nat.mul_le_mul_right _ (by omega)

theorem small_mono10 {X X' b b' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (hX : 1 ≤ X) (hXBound9 : X ≤ X')
    (hb : b ≤ b') (h : Small2 X b P) : Small2 X' b' P :=
  ⟨h.1.trans hb, h.2.trans ((Nat.pow_le_pow_right hX hb).trans (Nat.pow_le_pow_left hXBound9 _))⟩

theorem sized_mono {X X' L L' : ℕ} {σ K : Type} [CommRing K] {y : σ → K} {f : K} (hX : 1 ≤ X)
    (hXBound9 : X ≤ X') (hL : L ≤ L') (h : Sized2 X L y f) : Sized2 X' L' y f := by
  obtain ⟨P, hP, hs, he⟩ := h
  exact ⟨P, hP, small_mono10 hX hXBound9 (size_mono10 hL) hs, he⟩

theorem small_X2 {σ : Type} {N : ℕ} (hN : 1 ≤ N) (i : σ) :
    Small2 N 1 (MvPolynomial.X i : MvPolynomial σ ℤ) := by
  refine ⟨by simp [totalDegree_X], ?_⟩
  rw [show (MvPolynomial.X i : MvPolynomial σ ℤ) = monomial (Finsupp.single i 1) 1 from rfl,
    ArithmeticCore.UniformSelection.PolyNorms.SmallPolynomialEstimates.coeff_l1_norm_monomial]
  simpa using hN

theorem small_C {σ : Type} {N b : ℕ} (hb : 1 ≤ b) (n : ℤ) (hn : n.natAbs ≤ N) :
    Small2 N b (C n : MvPolynomial σ ℤ) := by
  refine ⟨by rw [totalDegree_C]; exact Nat.zero_le _, ?_⟩
  rw [show (C n : MvPolynomial σ ℤ) = monomial 0 n from rfl,
    ArithmeticCore.UniformSelection.PolyNorms.SmallPolynomialEstimates.coeff_l1_norm_monomial]
  exact hn.trans (by simpa using Nat.le_self_pow (by omega) N)

section Point
variable {K F : Type} [Field K] [Field F] (z : ArithmeticCore.V.RationalPoint2 K F)

theorem val_coe (y : z.A) : z.val y = z.φ y := by
  unfold ArithmeticCore.V.RationalPoint2.val; simp [y.2]

theorem mem_and_val_add {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x + y) = z.val x + z.val y := by
  have := val_coe z (⟨x, hx⟩ + ⟨y, hy⟩)
  rw [map_add, ← val_coe z ⟨x, hx⟩, ← val_coe z ⟨y, hy⟩] at this
  exact this

theorem mem_and_val_mul {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y := by
  have := val_coe z (⟨x, hx⟩ * ⟨y, hy⟩)
  rw [map_mul, ← val_coe z ⟨x, hx⟩, ← val_coe z ⟨y, hy⟩] at this
  exact this

theorem val_neg2 {x : K} (hx : x ∈ z.A) : z.val (-x) = -z.val x := by
  have := val_coe z (-⟨x, hx⟩)
  rw [map_neg, ← val_coe z ⟨x, hx⟩] at this
  exact this

theorem val_sub12 {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x - y) = z.val x - z.val y := by
  rw [sub_eq_add_neg, mem_and_val_add z hx (z.A.neg_mem hy), val_neg2 z hy, sub_eq_add_neg]

theorem val_intCast2 (n : ℤ) : z.val (n : K) = n := by
  have := val_coe z (n : z.A)
  rw [map_intCast] at this
  exact this

theorem val_natCast2 (n : ℕ) : z.val (n : K) = n := by exact_mod_cast val_intCast2 z n

theorem val_one2 : z.val (1 : K) = 1 := by exact_mod_cast val_natCast2 z 1

theorem val_zero2 : z.val (0 : K) = 0 := by exact_mod_cast val_natCast2 z 0

theorem sum_mem_and_val_sum5 {ι : Type} (s : Finset ι) (g : ι → K) (h : ∀ i ∈ s, g i ∈ z.A) :
    (∑ i ∈ s, g i) ∈ z.A ∧ z.val (∑ i ∈ s, g i) = ∑ i ∈ s, z.val (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using val_zero2 z
  | insert i s hi ih =>
    have hg : g i ∈ z.A := h i (Finset.mem_insert_self i s)
    obtain ⟨h1, h2⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi, mem_and_val_add z hg h1, h2]
    exact ⟨z.A.add_mem hg h1, rfl⟩

theorem prod_mem_and_val_prod2 {ι : Type} (s : Finset ι) (g : ι → K) (h : ∀ i ∈ s, g i ∈ z.A) :
    (∏ i ∈ s, g i) ∈ z.A ∧ z.val (∏ i ∈ s, g i) = ∏ i ∈ s, z.val (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using val_one2 z
  | insert i s hi ih =>
    have hg : g i ∈ z.A := h i (Finset.mem_insert_self i s)
    obtain ⟨h1, h2⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert hi, Finset.prod_insert hi, mem_and_val_mul z hg h1, h2]
    exact ⟨z.A.mul_mem hg h1, rfl⟩

theorem aeval_mem_and_val_aeval12 {ι : Type} (y : ι → K) (hy : ∀ i, y i ∈ z.A) (P : MvPolynomial ι ℤ) :
    aeval y P ∈ z.A ∧ z.val (aeval y P) = aeval (z.val ∘ y) P := by
  have e1 : aeval y P = ((aeval (fun i => (⟨y i, hy i⟩ : z.A)) P : z.A) : K) := by
    exact (MvPolynomial.comp_aeval_apply (fun i => (⟨y i, hy i⟩ : z.A))
      z.A.subtype.toIntAlgHom P).symm
  have e2 : z.val ∘ y = z.φ ∘ fun i => (⟨y i, hy i⟩ : z.A) := by
    funext i; exact val_coe z ⟨y i, hy i⟩
  refine ⟨e1 ▸ Subtype.coe_prop _, ?_⟩
  rw [e1, val_coe, e2]
  exact MvPolynomial.comp_aeval_apply _ z.φ.toIntAlgHom P

theorem det_mem_and_val_det4 {μ : Type} [Fintype μ] [DecidableEq μ] (M : Matrix μ μ K) (h : ∀ i j, M i j ∈ z.A) :
    M.det ∈ z.A ∧ z.val M.det = (M.map z.val).det := by
  have e1 : M.det = ((Matrix.of fun i j => (⟨M i j, h i j⟩ : z.A)).det : K) := by
    exact ((RingHom.map_det z.A.subtype (Matrix.of fun i j => (⟨M i j, h i j⟩ : z.A))).trans
      (congrArg Matrix.det (Matrix.ext fun i j => rfl))).symm
  refine ⟨e1 ▸ Subtype.coe_prop _, ?_⟩
  rw [e1, val_coe, RingHom.map_det]
  congr 1
  ext i j
  exact (val_coe z ⟨M i j, h i j⟩).symm

end Point

namespace Germ
variable {F : Type} [Field F] (𝒢 : Germ F)

theorem weightedSimplex_mono2 {X X' L L' : ℕ} {f : 𝒢.K} (hX : 1 ≤ X) (hXBound9 : X ≤ X') (hL : L ≤ L')
    (h : 𝒢.weightedSimplex X L f) : 𝒢.weightedSimplex X' L' f :=
  ⟨h.1, sized_mono hX hXBound9 hL h.2⟩

theorem boundary_mono {X X' L L' : ℕ} {κ : Type} {v : κ → Derivation ℚ 𝒢.K 𝒢.K} (hX : 1 ≤ X)
    (hXBound9 : X ≤ X') (hL : L ≤ L') (h : 𝒢.GridBoundary X L v) : 𝒢.GridBoundary X' L' v :=
  ⟨h.1, fun a i => 𝒢.weightedSimplex_mono2 hX hXBound9 hL (h.2 a i)⟩

theorem pointExpansion_mono {X X' L L' : ℕ} {κ β : Type} [Fintype κ] [Fintype β]
    {v : κ → Derivation ℚ 𝒢.K 𝒢.K} {u : β → Derivation ℚ 𝒢.K 𝒢.K} (hX : 1 ≤ X) (hXBound9 : X ≤ X')
    (hL : L ≤ L') (h : 𝒢.CompleteDerivationFrame X L v u) : 𝒢.CompleteDerivationFrame X' L' v u :=
  ⟨𝒢.boundary_mono hX hXBound9 hL h.1, h.2⟩

theorem nonexceptionalBound_mono {a a' X X' L L' : ℕ} {ι : Type} [Fintype ι] {f : ι → 𝒢.K} (ha : a ≤ a')
    (hX : 1 ≤ X) (hXBound9 : X ≤ X') (hL : L ≤ L') (h : 𝒢.NonexceptionalSUnitValuationBound a X L f) : 𝒢.NonexceptionalSUnitValuationBound a' X' L' f :=
  ⟨h.1.trans ha, fun l => ⟨𝒢.weightedSimplex_mono2 hX hXBound9 hL (h.2 l).1, (h.2 l).2⟩⟩

theorem locallyRealizable_mono_k {a X L k k' : ℕ} (hk : k' ≤ k) (h : 𝒢.Admissible4 a X L k) : 𝒢.Admissible4 a X L k' := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun H hH hs => h.2.2.2 H hH ?_⟩
  exact small_mono10 (by have := h.2.2.1; omega) le_rfl
    (size_mono10 (Nat.add_le_add_left (endpointCutWeight_mono_right a hk) L)) hs

theorem derivMatrix_smul_sum {κ μ ι : Type} [Fintype μ] (P : Matrix κ μ 𝒢.K)
    (v : μ → Derivation ℚ 𝒢.K 𝒢.K) (f : ι → 𝒢.K) (hP : ∀ a b, P a b ∈ 𝒢.z.A)
    (hWitness : ∀ b l, v b (f l) ∈ 𝒢.z.A) :
    𝒢.derivationEvalMatrix (fun a => ∑ b, P a b • v b) f = P.map 𝒢.z.val * 𝒢.derivationEvalMatrix v f := by
  ext a l
  simp only [derivationEvalMatrix, Matrix.of_apply, Matrix.mul_apply, Matrix.map_apply]
  rw [show (∑ b, P a b • v b) (f l) = ∑ b, P a b * v b (f l) by simp,
    (sum_mem_and_val_sum5 𝒢.z _ _ fun b _ => 𝒢.z.A.mul_mem (hP a b) (hWitness b l)).2]
  exact Finset.sum_congr rfl fun b _ => mem_and_val_mul 𝒢.z (hP a b) (hWitness b l)

end Germ

theorem Germ.boundedHeight_mono (𝒢 : Germ ℚ) {a a' X X' L L' : ℕ} {J : ℝ} {ι : Type} [Fintype ι]
    {f : ι → 𝒢.K} (ha : a ≤ a') (hX : 1 ≤ X) (hXBound9 : X ≤ X') (hL : L ≤ L') (hIndexJ : 0 ≤ J)
    (h : 𝒢.HeightBoundedValues a X L J f) : 𝒢.HeightBoundedValues a' X' L' J f :=
  ⟨𝒢.nonexceptionalBound_mono ha hX hXBound9 hL h.1, h.2.trans (by gcongr)⟩

theorem small_size_of_small_two {σ : Type} {N L : ℕ} (hN : 1 ≤ N) (P : MvPolynomial σ ℤ)
    (hP : Small2 N 2 P) : Small2 N (size L) P :=
  small_mono10 hN le_rfl (two_le_size3 L) hP

section GermSection
variable {F : Type} [Field F] (𝒢 : Germ F) {a X L : ℕ}
  (hIndep74 : ∀ (ι : Type) [Fintype ι] (y : ι → 𝒢.K) (P : MvPolynomial ι ℤ), 𝒢.s ≤ a → a ≤ L → 2 ≤ X →
    card ι ≤ 2 ^ a → (∀ l, 𝒢.weightedSimplex X L (y l)) → Small2 X (size L) P →
      𝒢.weightedSimplex X (L + endpointCutWeight a 1) (aeval y P))
include hIndep74

theorem weighted_add (hs : 𝒢.s ≤ a) (ha : 0 < a) (hStage9 : a ≤ L) (hX : 2 ≤ X) {f g : 𝒢.K}
    (hf : 𝒢.weightedSimplex X L f) (hg : 𝒢.weightedSimplex X L g) : 𝒢.weightedSimplex X (L + endpointCutWeight a 1) (f + g) := by
  have hS := ArithmeticCore.UniformSelection.PolyNorms.small_poly_closure2
  have h := hIndep74 (Fin 2) ![f, g] (MvPolynomial.X 0 + MvPolynomial.X 1) hs hStage9 hX
    (by rw [Fintype.card_fin]; simpa using Nat.pow_le_pow_right (show 0 < 2 by norm_num) ha)
    (fun l => by fin_cases l <;> simpa) (small_size_of_small_two (by omega) _
      ((hS (Fin 2) X 1 1 _ _ hX).2.2.1 (small_X2 (by omega) 0) (small_X2 (by omega) 1)))
  simpa using h

theorem weightedSimplex_mul (hs : 𝒢.s ≤ a) (ha : 0 < a) (hStage9 : a ≤ L) (hX : 2 ≤ X) {f g : 𝒢.K}
    (hf : 𝒢.weightedSimplex X L f) (hg : 𝒢.weightedSimplex X L g) : 𝒢.weightedSimplex X (L + endpointCutWeight a 1) (f * g) := by
  have hS := ArithmeticCore.UniformSelection.PolyNorms.small_poly_closure2
  have h := hIndep74 (Fin 2) ![f, g] (MvPolynomial.X 0 * MvPolynomial.X 1) hs hStage9 hX
    (by rw [Fintype.card_fin]; simpa using Nat.pow_le_pow_right (show 0 < 2 by norm_num) ha)
    (fun l => by fin_cases l <;> simpa) (small_size_of_small_two (by omega) _
      ((hS (Fin 2) X 1 1 _ _ hX).2.2.2.1 (small_X2 (by omega) 0) (small_X2 (by omega) 1)))
  simpa using h

theorem weighted_neg (hs : 𝒢.s ≤ a) (hStage9 : a ≤ L) (hX : 2 ≤ X) {f : 𝒢.K} (hf : 𝒢.weightedSimplex X L f) :
    𝒢.weightedSimplex X (L + endpointCutWeight a 1) (-f) := by
  have hS := ArithmeticCore.UniformSelection.PolyNorms.small_poly_closure2
  have h := hIndep74 (Fin 1) ![f] (-MvPolynomial.X 0) hs hStage9 hX
    (by rw [Fintype.card_fin]; exact Nat.one_le_two_pow)
    (fun l => by fin_cases l; simpa)
    (small_mono10 (by omega) le_rfl (by have := two_le_size3 L; omega)
      ((hS (Fin 1) X 1 1 (MvPolynomial.X 0) 0 hX).2.1 (small_X2 (by omega) 0)))
  simpa using h

theorem weighted_sub (hs : 𝒢.s ≤ a) (ha : 0 < a) (hStage9 : a ≤ L) (hX : 2 ≤ X) {f g : 𝒢.K}
    (hf : 𝒢.weightedSimplex X L f) (hg : 𝒢.weightedSimplex X L g) : 𝒢.weightedSimplex X (L + endpointCutWeight a 1) (f - g) := by
  have hS := ArithmeticCore.UniformSelection.PolyNorms.small_poly_closure2
  have h := hIndep74 (Fin 2) ![f, g] (MvPolynomial.X 0 + -MvPolynomial.X 1) hs hStage9 hX
    (by rw [Fintype.card_fin]; simpa using Nat.pow_le_pow_right (show 0 < 2 by norm_num) ha)
    (fun l => by fin_cases l <;> simpa) (small_size_of_small_two (by omega) _
      ((hS (Fin 2) X 1 1 _ _ hX).2.2.1 (small_X2 (by omega) 0)
        ((hS (Fin 2) X 1 1 (MvPolynomial.X 1) 0 hX).2.1 (small_X2 (by omega) 1))))
  simpa [sub_eq_add_neg] using h

end GermSection

end ArithmeticCore.V.AtlasAssembly
